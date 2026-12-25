"""Check actual compiler output, names, axioms, semantics and dependencies."""
import re
from collections import Counter, defaultdict
from pathlib import Path
import bridge
from ledger import check, same, sha, ALLOWED, BASE
from harness import run, simple, report

PRINCIPAL = ["Erdos278.erdos_278.parts.i","Erdos278.erdos_278_min"]
WITNESS = "Erdos278.erdos_278_witness"
KERNEL_CASES = PRINCIPAL + ['Erdos278.sparse_maximum','Erdos278.ray_maximum',
            'Frontier.Rays.basis','Frontier.Tariff.iff_exact',
            'Erdos278.frequency_maximum','Frontier.Frequency.join',
            'Frontier.Anchor.threshold','Frontier.Abundant.correct',
            'Frontier.Scale.separation',
             'Erdos278.column_maximum','Erdos278.column_witness',
             'Erdos278.column_bound','Frontier.Peel.criterion',
             'Frontier.Peel.shortest','Frontier.Peel.sharp',
             'Frontier.Range.ceiling','Frontier.Range.optimal',
             'Frontier.Conflict.queries','Frontier.Conflict.computed',
             'Frontier.Conflict.simultaneous','Frontier.Conflict.strict_example',
             'Frontier.Conflict.trim_exact','Frontier.Six.certificate',
             'Frontier.Six.common_price','Frontier.Six.quantifiers',
             'Frontier.Six.family',
             'Erdos278.bag_maximum','Erdos278.bag_witness',
             'Erdos278.bag_bound','Frontier.Sieve.exact_lift',
             'Frontier.Sieve.stable','Frontier.Sieve.bounded',
             'Frontier.Sieve.counted','Frontier.Bags.available',
             'Frontier.Bags.repainted','Frontier.Bags.sound',
             'Frontier.Bags.ordered','Frontier.Bags.false_subtraction',
             'Frontier.Bags.Cycle.compared','Frontier.Paths.possible',
             'Frontier.Paths.exact','Frontier.Paths.interchangeable',
             'Frontier.Paths.answer','Frontier.Paths.lower_exact',
             'Frontier.Paths.upper_order','Frontier.Paths.Example.detour',
             'Frontier.Cuts.Model.round','Frontier.Cuts.Model.solve',
             'Frontier.Cuts.reduction','Frontier.Cuts.core']
AX = re.compile(r"^'([^\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",re.M)

def axioms(text,roots):
    entries = AX.findall(text)
    same((name for name,_ in entries),roots,"axiom reports")
    check(not AX.sub('',text).strip(),'unparsed axiom output')
    results = {}
    for name,deps in entries:
        found = [i.strip() for i in deps.split(",")] if deps.strip() else []
        check(len(found)==len(set(found)) and set(found)<=ALLOWED,
              f'forbidden dependency of {name}: {set(found)-ALLOWED}')
        results[name] = sorted(found)
    return results

def reject(action,expected):
    try: action()
    except ValueError as e:
        if expected in str(e): return str(e)
        raise
    raise ValueError(f'negative control failed: {expected}')

def imports(old):
    return 'import Frontier\nimport Interface\n' + ('import Legacy\n' if old else '')

def lean(root,logs,title,content,*,extra=None,fail=False):
    source=root/(title+'.lean')
    check(not source.exists(),"consumer file already exists")
    source.write_text(content)
    # The frontend reads the limit before elaborating the file.
    options = ['-DmaxErrors=400'] if title == 'Changed' else []
    return run(['lake','env','lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false',*options,source.name],
               root,logs/(title+'.log'),extra=extra,fail=fail)

def audit(root,logs,roots,old):
    cmd=imports(old)+''.join('#print axioms '+n+'\n' for n in roots)
    text=lean(root,logs,"Declarations",cmd)
    results=axioms(text,roots)
    report(logs/"axioms.json",results)
    check(all(set(results[n])==ALLOWED for n in PRINCIPAL+[WITNESS]),"unexpected final axiom set")
    return results,text

def negatives(root,logs,roots,text):
    # All mutations are isolated from the accepted modules and each other.
    program = 'import Frontier.Bags.Combine\nimport Frontier.Bags.Odd\nimport Frontier.Cuts.Core\nimport Frontier.Paths.Walk\nimport Frontier.Conflict.Restore\nimport Frontier.Conflict.Example\nimport Frontier.Conflict.Trim\nimport Frontier.Six.Family\nimport Frontier.Peel.Answer\nimport Frontier.Range.Optimal\nimport Frontier.Minimum\nimport Frontier.Compact.Answer\nimport Frontier.Backtrack.Density\nimport Frontier.Frequency.Density\nimport Frontier.Scale.Separation\n'
    blocks = {}
    for name,c in bridge.controls():
        c = c.split("import Frontier.Minimum\n",1)[1].replace("FCQuestion",name)
        lo=program.count('\n')+1
        program += c + '\n'
        hi=program.count('\n')
        blocks[name]=(lo,hi)
    output=lean(root,logs,'Changed',program,fail=True)
    diagnostics = list(re.finditer(r'^Changed\.lean:(\d+):\d+: error(?:\([^)]*\))?:',output,re.M))
    check(diagnostics,'no semantic rejection')
    check('maximum number of errors' not in output.lower(),'semantic controls truncated')
    check('timeout' not in output.lower() and 'maximum number of heartbeats' not in output,
          'resource limit in semantic test')
    markers={"DifferentSet":"candidate_maximum","DifferentLimit":"candidate_density",
             "DifferentMinimum":"candidate_minimum","DifferentAnswer":"formula",
             "DifferentBudget":"compact_labels","DifferentRay":"ray_formula",
             "DifferentBuild":"ray_labels","DifferentFrequency":"frequency_formula",
             "DifferentRequest":"frequency_labels","DifferentCorrection":"closed_formula",
             "DifferentPower":"many_values","DifferentColumn":"column_formula",
             "DifferentResidue":"column_labels","DifferentTree":"column_tree",
             "DifferentExponent":"column_bound","DifferentTests":"pair_tests",
             "DifferentRatio":"range_ratio","DifferentError":"range_gap","DifferentUpper":"range_square",
             "DifferentKey":"prefix_key","DifferentResidual":"prefix_rest",
             "DifferentRestore":"prefix_labels",
             "DifferentFit":"prefix_fits",
             "DifferentExtends":"prefix_score",
             "DifferentFixed":"fixed_prefix",
             "DifferentAdaptive":"adaptive_prefix",
             "DifferentSix":"prefix_counts",
             "DifferentThreshold":"price_test",
             "DifferentPrice":"price_value",
             "DifferentBagValue":"bag_value",
             "DifferentBagResidues":"bag_residues",
             "DifferentBagCount":"bag_bound",
             "DifferentDepth":"bag_width",
             "DifferentPlaces":"bag_places",
             "DifferentStrict":"bag_safe",
             "DifferentSieve":"bag_net",
             "DifferentMatch":"bag_match",
             "DifferentLift":"bag_lift",
             "DifferentPathKey":"path_key",
             "DifferentInterior":"path_test",
             "DifferentPins":"path_response",
             "DifferentMasks":"path_response",
             "DifferentCounts":"path_exact",
             "DifferentScale":"cut_score",
             "DifferentRounding":"cut_size",
             "DifferentParity":"cut_edges",
             "DifferentCutBits":"cut_length"}
    hits={}
    lines=program.splitlines()
    for name,(lo,hi) in blocks.items():
        first=next(i for i in range(lo,hi+1) if lines[i-1].startswith('theorem '+markers[name]+' '))
        last=next(i for i in range(first,hi+1) if ':= rfl' in lines[i-1])
        valid=[]
        for i,err in enumerate(diagnostics):
            loc=int(err[1])
            msg=output[err.end():diagnostics[i+1].start() if i+1<len(diagnostics) else len(output)]
            if first<=loc<=last and 'rfl' in msg and 'type mismatch' in msg.lower():
                valid.append(loc)
        check(valid,'wrong semantic failure '+name)
        hits[name]=valid
    # True is deliberately justified by an extraneous postulate. This
    # file must elaborate, then the actual axiom policy must reject it.
    t=lean(root,logs,'Untrusted',
        'import Frontier.Minimum\naxiom Unapproved278 : True\ntheorem dependent278 : True := Unapproved278\n#print axioms dependent278\n')
    hits['postulate']=reject(lambda: axioms(t,['dependent278']),'forbidden dependency')
    check('Unapproved278' in hits['postulate'],'expected test postulate')
    missing='Erdos278.erdos_278.parts.i_removed'
    absent=lean(root,logs,'Absent','import Frontier.Minimum\n#check '+missing+'\n',fail=True)
    check(missing in absent and 'unknown' in absent.lower(),'wrong missing-name rejection')
    hits["missingName"]=missing
    hits["empty"]=reject(lambda: axioms("",roots),"axiom reports")
    drop=AX.sub(lambda m: '' if m[1]==PRINCIPAL[0] else m[0],text)
    hits["incomplete"]=reject(lambda: axioms(drop,roots),"axiom reports")
    hits["duplicate"]=reject(lambda: axioms(text+text,roots),"axiom reports")
    report(logs/'negative.json',hits)

def built(root,mods):
    path=root/'.lake/build/lib/lean'
    objects={'.'.join(p.relative_to(path).with_suffix('').parts):p for p in path.rglob('*.olean')}
    same(objects,mods,'exact project object set')
    return {n:sha(p) for n,p in objects.items()}

def check_replay(text,mods):
    check('found a problem' not in text and 'PANIC' not in text,'leanchecker failure')
    names=re.findall(r'^replaying (\S+)$',text,re.M)
    same(names,mods,'exact leanchecker inventory')
    return len(names)

def replay(root,logs,mods,old):
    targets=['Frontier','Interface']+(['Erdos278','Legacy'] if old else [])
    out=run(['lake','env','leanchecker','-v',*targets],root,logs/'replay.log')
    count=check_replay(out,mods)
    reject(lambda: check_replay("",mods),"exact leanchecker")
    reject(lambda: check_replay(out.replace('replaying Frontier.Maximum\n',''),mods),"exact leanchecker")
    return count

def fresh(root,logs,roots,old):
    graph=logs/'graph'
    graph.mkdir()
    with (graph/'required.tsv').open('x') as out:
        for n,(k,m,l) in roots.items():
            out.write(f"{n}\t{k}\t{m}\t{l}\n")
    code=imports(old)+(BASE/'checks/Fresh.lean.txt').read_text()
    msg=lean(root,logs,'Empty',code,extra={'GRAPH278':str(graph.resolve())})
    same(re.findall('^CHECKED (.+)$',msg,re.M),roots,'empty replay')
    same(re.findall('^VALID (.+)$',msg,re.M),KERNEL_CASES,'valid kernel copies')
    same(re.findall('^REJECTED (.+) declTypeMismatch$',msg,re.M),KERNEL_CASES,'wrong kernel types')
    stats=re.findall(r'^EMPTY REPLAY OK (\d+) (\d+) (\d+)$',msg,re.M)
    check(len(stats)==1 and stats==re.findall(r'^GRAPH (\d+) (\d+) (\d+)$',msg,re.M),'replay output')
    return tuple(map(int,stats[0]))

def graph_audit(logs,roots,counts,ax):
    """Compute independent forward and reverse reachability.
    No precomputed graph is read from the package."""
    folder=logs/'graph'
    nodes={}
    for line in (folder/'nodes.tsv').read_text().splitlines():
        name,k,m=line.split('\t')
        check(name not in nodes,'nonunique dependency label '+name)
        nodes[name]=(k,m)
    check(all(nodes.get(n)==row[:2] for n,row in roots.items()),'graph root inventory')
    adj=defaultdict(set)
    rev=defaultdict(set)
    lines=0
    with (folder/'edges.tsv').open() as f:
        for line in f:
            a,r,b=line.rstrip('\n').split('\t')
            check(a in nodes and b in nodes and r in {'type','body','structure'},'bad dependency data')
            adj[a].add(b)
            rev[b].add(a)
            lines+=1
    check(counts==(len(roots),len(nodes),lines),'wrong replay counts')
    check({n for n,(k,m) in nodes.items() if k=='axiom'}==ALLOWED,'wrong kernel axioms')
    def closure(seeds,g):
        frontier=list(seeds)
        result=set()
        while frontier:
            n=frontier.pop()
            if n not in result:
                result.add(n)
                frontier.extend(g[n])
        return result
    same(closure(roots,adj),nodes,'independent graph closure')
    reach={p:closure([p],rev) for p in ALLOWED}
    for n in roots:
        check(set(ax[n])=={p for p in ALLOWED if n in reach[p]},'axiom graph mismatch '+n)
    essential={PRINCIPAL[0]:['Frontier.certificate','Frontier.root_optimal','Frontier.complete',
        'Frontier.sound','Frontier.combine_exact','Frontier.table','Frontier.prune','Frontier.limits'],
        PRINCIPAL[1]:['Frontier.common_le','Frontier.aligned_formula','Frontier.limits'],
        WITNESS:['Erdos278.residues','Frontier.witness','Frontier.root_optimal'],
        'Erdos278.erdos_278.parts.i.answer':['Frontier.holes','Frontier.table','Frontier.prune'],
        'Erdos278.residues':['Frontier.witness','Frontier.table','Frontier.prune'],
        'Frontier.Supports.join':['Frontier.shift_left','Frontier.PriceLe.many','Frontier.split_invoice'],
        'Erdos278.residues_reduced':['Frontier.reduced','Frontier.witness_reduced'],
        'Frontier.reoptimized_distinct_iff':['Frontier.Detection.testing','Frontier.Detection.Tuning.lexical',
          'Frontier.Detection.caught_exact','Frontier.Detection.sufficient',
          'Frontier.Detection.restored_imp','Frontier.Detection.lex_rigid','Frontier.Detection.recover_mass',
          'Frontier.Detection.distinct','Frontier.Detection.foreign','Frontier.Detection.cover_all'],
        'Frontier.reoptimized_iff':['Frontier.tails_iff','Frontier.Relabel.rigidity'],
        'Frontier.Barrier.profile_barrier':['Frontier.Barrier.forces','Frontier.Barrier.cluster'],
        'Frontier.Barrier.sharp':['Frontier.Barrier.profile_barrier','Frontier.Barrier.exact_width'],
        'Frontier.Forcing.exact_menu':['Frontier.Forcing.essential','Frontier.Forcing.prescribed',
            'Frontier.Forcing.fit','Frontier.Forcing.prime_between','Frontier.Forcing.mask_sum',
            'Frontier.Forcing.eliminate','Frontier.Barrier.identify','Frontier.two_prices_iff'],
        'Frontier.distinct_two_iff':['Frontier.Dyadic.masks','Frontier.Dyadic.integer_gap','Frontier.Dyadic.to_prices'],
        'Frontier.Family.distinct_counts':['Frontier.Family.seed_theorem','Frontier.Family.fixed_word',
            'Frontier.private_step','Frontier.Barrier.identify'],
        'Frontier.Tower.minimum_product':['Frontier.Tower.paid','Frontier.Tower.split'],
        'Frontier.Tower.first':['Frontier.Tower.first_hole','Frontier.Tower.split'],
        'Erdos278.sparse_maximum':['Frontier.Compact.sparse_bound','Frontier.Compact.sparse_count',
            'Frontier.Compact.triangle','Frontier.Compact.transfer','Frontier.Compact.within_span',
            'Frontier.Compact.code','Frontier.Compact.small_improves','Frontier.Compact.measure',
            'Frontier.Compact.generate_complete','Frontier.limits'],
        'Erdos278.sparse_witness':['Frontier.Compact.output_small','Erdos278.sparse_formula'],
        'Erdos278.sparse_formula':['Frontier.Compact.sparse_agrees','Frontier.certificate'],
        'Erdos278.short_residues':['Frontier.Compact.volume','Frontier.Compact.trials','Frontier.Compact.generate'],
        'Erdos278.covered_in_period':['Frontier.Compact.volume','Frontier.Compact.trials','Frontier.Compact.generate'],
        'Frontier.First.compact_value':['Erdos278.covered_in_period','Erdos278.short_residues'],
        'Frontier.Route.first_safe':['Frontier.Route.retarget','Frontier.Route.change','Frontier.Route.actual',
            'Frontier.Compact.simultaneous','Frontier.Route.Step'],
        'Frontier.Route.by_flips':['Frontier.Route.to_complete','Frontier.Route.one_digit','Frontier.Route.gather',
            'Frontier.Route.rectangle','Frontier.Route.change','Frontier.Route.submodular','Frontier.pack_iff'],
        'Frontier.Cut.product_iff':['Frontier.Cut.bounds','Frontier.Cut.surcharge',
            'Frontier.Cut.center','Frontier.Cut.unique_full','Frontier.Cut.average_rates'],
        'Frontier.Cut.universal_iff':['Frontier.Cut.single_forces','Frontier.Cut.product_iff','Frontier.Cut.probe_gcd'],
        'Frontier.Cut.Small.all_lost':['Frontier.Cut.Small.measured','Frontier.Cut.calibrate','Frontier.root_optimal'],
        'Frontier.Cut.packed':['Frontier.Cut.lower','Frontier.Cut.upper','Frontier.Cut.tight_rates'],
        'Frontier.Cut.covers_iff':['Frontier.Cut.demands_iff','Frontier.Cut.included'],
        'Frontier.Layer.unbounded':['Frontier.Layer.exact','Frontier.Layer.triple','Frontier.Layer.pair','Frontier.Layer.series'],
        'Frontier.Layer.Large.certified':['Frontier.Layer.triple','Frontier.Layer.equation','Frontier.Layer.Large.data_ok'],
        'Frontier.Glue.levels_iff':['Frontier.Glue.solvable','Frontier.Glue.extend_one',
            'Frontier.Glue.shift','Frontier.Cut.cell'],
        'Frontier.Difference.decide_iff':['Frontier.Difference.solve','Frontier.Difference.correct',
            'Frontier.Difference.common','Frontier.Difference.pivot','Frontier.Glue.board_iff'],
        'Frontier.Glue.visible_lock':['Frontier.Glue.detect','Frontier.Glue.pair_visible',
            'Frontier.Glue.superpose','Frontier.Glue.corrector','Frontier.Glue.retract',
            'Frontier.Glue.lock_necessary','Frontier.Glue.constant_test'],
        'Frontier.Layered.same_vectors':['Frontier.Layered.made_result','Frontier.Layered.covers',
            'Frontier.Layered.optimal','Frontier.Layered.local_best','Frontier.Difference.agree',
            'Frontier.Difference.decide_iff','Frontier.Difference.realization','Frontier.Glue.least_lock'],
        'Frontier.Hybrid.same_vectors':['Frontier.Hybrid.realize','Frontier.Hybrid.lift_eq',
            'Frontier.Hybrid.layer_opt','Frontier.Hybrid.compress','Frontier.Hybrid.finite_compress',
            'Frontier.Hybrid.products','Frontier.Hybrid.repeats','Frontier.Compact.triangle',
            'Frontier.Compact.transfer','Frontier.Compact.measure','Frontier.Hybrid.admissible',
            'Frontier.Glue.least_lock','Frontier.Difference.same'],
        'Frontier.Hybrid.covers':['Frontier.Hybrid.compress','Frontier.Hybrid.layer_opt','Frontier.Hybrid.results'],
        'Frontier.Hybrid.work':['Frontier.Hybrid.aggregate','Frontier.Hybrid.weighted','Frontier.Hybrid.harmonic_le'],
        'Frontier.Hybrid.total_edges':['Frontier.Hybrid.repeats','Frontier.Hybrid.original'],
        'Frontier.Packing.exact_sets':['Frontier.Packing.enlarge_period','Frontier.Packing.from_set','Frontier.Packing.top',
            'Frontier.Packing.all_far','Frontier.Packing.simulate','Frontier.Packing.process',
            'Frontier.Packing.replace','Frontier.Packing.upper','Frontier.Packing.lower',
            'Frontier.Packing.reference','Frontier.Packing.charge','Frontier.Packing.cover','Nat.Primes.not_summable_one_div',
            'Frontier.Packing.capacity','Frontier.Packing.stage','Frontier.Packing.window',
            'Frontier.Packing.batch','Frontier.Packing.gain','Frontier.Packing.mark',
            'Frontier.Packing.heaviest','Frontier.tails_iff','Frontier.Grid.lists_realize'],
        'Frontier.Packing.arbitrary':['Frontier.Packing.all_far','Frontier.tails_iff'],
        'Frontier.Menu.property':['Frontier.Menu.forced','Frontier.Menu.test','Frontier.Menu.must',
            'Frontier.Menu.return_eq','Frontier.Menu.identify','Frontier.Menu.generic',
            'Frontier.Menu.radix','Frontier.Menu.best','Frontier.Menu.step',
            'Frontier.Relabel.force','Frontier.Relabel.bijection','Frontier.Relabel.point',
            'Frontier.Relabel.pair_test','Frontier.Packing.exact_sets','Frontier.Menu.minimum',
            'Frontier.Menu.criterion'],
        'Frontier.Menu.exists_basis':['Frontier.Menu.reduce','Frontier.Menu.drop','Frontier.Menu.basic',
            'Frontier.sound','Frontier.complete'],
        'Frontier.Menu.physical':['Frontier.Menu.property','Frontier.Menu.retained','Frontier.Menu.count',
            'Frontier.observe_glue','Frontier.Cut.stitch_self'],
        'Frontier.Orbit.motion_iff':['Frontier.Orbit.extend','Frontier.Orbit.atoms'],
        'Frontier.Orbit.width':['Frontier.Orbit.order_iff','Frontier.Orbit.factors','Frontier.Orbit.fixed',
            'Frontier.Orbit.hear','Frontier.sound','Frontier.complete'],
        'Frontier.Orbit.canonical':['Frontier.Orbit.inevitable','Frontier.Orbit.pattern_iff','Frontier.Orbit.surjective',
            'Frontier.Orbit.match_iff'],
        'Frontier.Orbit.rule':['Frontier.Orbit.encode','Frontier.Orbit.permitted','Frontier.Orbit.digit'],
        'Frontier.Orbit.two':['Frontier.Orbit.two_iff','Frontier.Orbit.exact','Frontier.Orbit.match_iff',
            'Frontier.Orbit.inevitable'],
        'Frontier.Orbit.join':['Frontier.Orbit.pay_once','Frontier.Orbit.lift','Frontier.Orbit.prices_once',
            'Frontier.Orbit.prime_case','Frontier.Orbit.full_case','Frontier.shift_left',
            'Frontier.split_invoice'],
        'Frontier.Orbit.full_case':['Frontier.Relabel.extract','Frontier.Relabel.pair_test'],
        'Frontier.Orbit.prime_case':['Frontier.Orbit.prime_motion','Frontier.Orbit.legal_threshold','Frontier.Orbit.levels'],
        'Frontier.Prescribe.universal':['Frontier.Prescribe.Tags.force','Frontier.Prescribe.Tags.separate','Frontier.Prescribe.Tags.injective',
            'Frontier.Prescribe.optimal','Frontier.Prescribe.reduced_iff'],
        'Frontier.Prescribe.graphs':['Frontier.Prescribe.size','Frontier.Prescribe.Tags.force','Frontier.Prescribe.optimal',
            'Frontier.Prescribe.reduced_iff','Frontier.Prescribe.pair','Frontier.Prescribe.realize',
            'Frontier.Prescribe.classify','Frontier.Prescribe.detect','Frontier.Orbit.prescribed',
            'Frontier.Menu.physical','Frontier.Orbit.prices','Frontier.Orbit.strict',
            'Frontier.Orbit.match_iff','Frontier.Orbit.hear','Frontier.Orbit.extend',
            'Frontier.Orbit.atoms','Frontier.Barrier.identify','Erdos278.erdos_278.parts.i.answer'],
        'Frontier.Frozen.exact':['Frontier.Frozen.arbitrary','Frontier.Frozen.probes','Frontier.Frozen.integral',
            'Frontier.Frozen.thin','Frontier.Frozen.squeeze','Frontier.Frozen.read'],
        'Frontier.Frozen.Four.canonical_good':['Frontier.Frozen.Four.valid','Frontier.Frozen.Four.invariant','Frontier.Menu.property',
            'Frontier.Frozen.Four.shape','Frontier.Frozen.Four.essential','Frontier.Frozen.Four.first',
            'Frontier.Frozen.Four.second','Frontier.Frozen.Four.third','Frontier.Frozen.Four.fourth',
            'Frontier.Frozen.Four.last'],
        'Frontier.Frozen.Four.without':['Frontier.Frozen.Four.invariant','Frontier.Frozen.Four.loses','Frontier.Frozen.Four.display'],
        'Frontier.Frozen.Four.actual':['Frontier.Frozen.probes','Frontier.Frozen.Four.loses','Frontier.Menu.count',
            'Frontier.Frozen.Four.display'],
        'Frontier.Orbit.sufficient':['Frontier.Relabel.pay'],
        'Frontier.Reserve.supply':['Frontier.Reserve.multiplier','Frontier.Reserve.tune','Frontier.Reserve.pairs',
            'Frontier.Reserve.narrow','Frontier.Reserve.thin','Frontier.Reserve.short_bound',
            'Frontier.Reserve.binomial','Frontier.Reserve.single','Frontier.Reserve.supplies',
            'Frontier.Reserve.removed','Frontier.Reserve.broad','Frontier.Forcing.log_lattice',
            'Frontier.Forcing.fit_large'],
        'Frontier.Balance.force':['Frontier.Balance.force_aux','Frontier.Balance.Scheme.clean','Frontier.Balance.Scheme.iterate',
            'Frontier.Balance.Scheme.improve','Frontier.Balance.Scheme.follow','Frontier.Balance.determine',
            'Frontier.Balance.before','Frontier.Balance.short','Frontier.Balance.unique',
            'Frontier.Balance.game','Frontier.Balance.start','Frontier.Balance.setup',
            'Frontier.Balance.portion','Frontier.Balance.advance','Frontier.Balance.recover_all',
            'Frontier.Balance.scale_order','Frontier.Balance.raw_nonzero','Frontier.Balance.permute',
            'Frontier.Balance.Permuted.step','Frontier.Balance.Shape.near','Frontier.Balance.quadratic',
            'Frontier.Balance.Shape.frame','Frontier.Balance.chart','Frontier.Menu.radix',
            'Frontier.Balance.Room.full','Frontier.Balance.Room.batch','Frontier.Balance.Room.row',
            'Frontier.Balance.precision','Frontier.Balance.Spent.next','Frontier.Reserve.pool',
            'Frontier.Reserve.supply','Frontier.Packing.plenty'],
        'Frontier.Balance.physical':['Frontier.Balance.force','Frontier.Balance.literal','Frontier.Balance.block',
            'Frontier.Balance.realize','Frontier.Balance.same','Frontier.Orbit.factors',
            'Frontier.Cut.glue','Frontier.Balance.Allowed.shared'],
        'Frontier.Seal.prescribe':['Frontier.Seal.integer','Frontier.Seal.strong','Frontier.Seal.extend',
            'Frontier.Seal.marked','Frontier.Seal.markers','Frontier.Seal.common',
            'Frontier.Seal.same_link','Frontier.Seal.Graph.best','Frontier.Compact.monotone',
            'Frontier.Seal.detect','Frontier.Seal.read','Frontier.Seal.Extra.chain',
            'Frontier.Seal.Extra.shared','Frontier.Orbit.hear','Frontier.Orbit.match_iff',
            'Frontier.Balance.physical','Frontier.Prescribe.optimal','Frontier.Prescribe.reduced_iff'],
        'Frontier.Seal.graphs':['Frontier.Seal.decorated','Frontier.Seal.prescribe','Frontier.Prescribe.size',
            'Frontier.Prescribe.realize','Frontier.Orbit.exact','Frontier.Orbit.fixed',
            'Erdos278.erdos_278.parts.i.answer'],
        'Erdos278.ray_answer':['Erdos278.ray_holes','Frontier.Backtrack.cost','Frontier.Backtrack.entry',
            'Frontier.Rays.numeric','Frontier.Rays.grid','Frontier.Rays.demand',
            'Frontier.Rays.raw','Frontier.Rays.output','Frontier.Rays.fuse',
            'Frontier.Rays.steps','Frontier.Rays.cross','Frontier.Rays.filterOne',
            'Frontier.Rays.screen','Frontier.Rays.check','Frontier.Rays.candidates',
            'Frontier.Tariff.bank','Frontier.combine'],
        'Erdos278.ray_residues':['Frontier.Backtrack.witness','Frontier.Backtrack.entry','Frontier.Backtrack.build',
            'Frontier.Backtrack.ask','Frontier.Backtrack.reply','Frontier.Backtrack.fits',
            'Frontier.Backtrack.replay','Frontier.Backtrack.motions','Frontier.Backtrack.turn',
            'Frontier.Backtrack.finish','Frontier.Backtrack.adjust','Frontier.Backtrack.seed',
            'Frontier.Rays.numeric','Frontier.Rays.grid','Frontier.Hybrid.liftLow'],
        'Erdos278.ray_maximum':['Erdos278.ray_answer','Erdos278.ray_residues','Erdos278.ray_certificate',
            'Erdos278.ray_witness','Frontier.Backtrack.optimal','Frontier.Backtrack.construct',
            'Frontier.Backtrack.best','Frontier.Backtrack.member','Frontier.Backtrack.origin',
            'Frontier.Backtrack.respond','Frontier.Backtrack.exists_reply','Frontier.Backtrack.replied',
            'Frontier.Backtrack.done','Frontier.Backtrack.turn_eq','Frontier.Backtrack.finite_change',
            'Frontier.Backtrack.adjust_pack','Frontier.Backtrack.replay_eq','Frontier.Backtrack.padded',
            'Frontier.Backtrack.back','Frontier.Backtrack.leaf','Frontier.Rays.solve',
            'Frontier.Rays.deletion','Frontier.Rays.swept','Frontier.Rays.test',
            'Frontier.Rays.basis','Frontier.Rays.integral','Frontier.Rays.exact_scale',
            'Frontier.Rays.find_pair','Frontier.Rays.adequate','Frontier.Rays.point',
            'Frontier.Rays.substituting','Frontier.Rays.no_worse','Frontier.Rays.repair_scaled',
            'Frontier.Rays.seek','Frontier.Rays.transfer','Frontier.Rays.ratio',
            'Frontier.Rays.passes','Frontier.Rays.obeys','Frontier.Rays.backed',
            'Frontier.Rays.extend','Frontier.Rays.legal','Frontier.Rays.empty',
            'Frontier.Rays.one','Frontier.Relax.repair_trim','Frontier.Relax.mixed',
            'Frontier.Menu.must','Frontier.Orbit.lift','Frontier.Orbit.motion_iff',
            'Frontier.Tariff.certificate','Frontier.Alternative.integral','Frontier.PriceLe.many',
            'Frontier.shift_left','Frontier.Hybrid.agrees','Frontier.combine_exact',
            'Frontier.lift_complement','Frontier.reduce_iff','Frontier.tally_complement',
            'Frontier.limits'],
        'Erdos278.ray_agrees':['Erdos278.ray_answer','Frontier.Backtrack.crosscheck','Frontier.root_optimal',
            'Frontier.Backtrack.optimal'],
        'Frontier.Rays.count_checks':['Frontier.Rays.size','Frontier.Rays.bound','Frontier.Rays.candidates'],
        'Frontier.Rays.minimum':['Frontier.Rays.solve','Frontier.Menu.property','Frontier.Menu.minimum'],
        'Frontier.Rays.fuse_size':['Frontier.Rays.finite','Frontier.Rays.number','Frontier.Rays.bound',
            'Frontier.Rays.size','Frontier.Rays.output_size','Frontier.Rays.budget'],
        'Frontier.Rays.recovery':['Frontier.Rays.find_pair','Frontier.Rays.exact_scale','Frontier.Relax.splice',
            'Frontier.Menu.must','Frontier.Orbit.motion_iff'],
        'Frontier.Relax.recovery':['Frontier.Relax.basis','Frontier.Relax.recognize','Frontier.Relax.realize',
            'Frontier.Relax.retrieve','Frontier.Relax.covers','Frontier.Relax.replaceable',
            'Frontier.Relax.repair','Frontier.Relax.repair_trim','Frontier.Relax.mixed',
            'Frontier.Relax.restore','Frontier.Relax.splice','Frontier.Relax.rule',
            'Frontier.Relax.present','Frontier.Menu.must','Frontier.Orbit.lift'],
        'Erdos278.lp_maximum':['Erdos278.lp_certificate','Frontier.Tariff.iff_exact','Frontier.Tariff.optimum',
            'Frontier.Tariff.lower','Frontier.Tariff.realize','Frontier.Tariff.actual',
            'Frontier.Tariff.tariff','Frontier.Tariff.collect','Frontier.Tariff.count',
            'Frontier.Tariff.weak','Frontier.Tariff.rational','Frontier.Tariff.load_bound',
            'Frontier.Tariff.certificate','Frontier.Alternative.iff_mix','Frontier.Alternative.integral',
            'Frontier.Alternative.closed','Frontier.Alternative.grow','Frontier.Alternative.lift',
            'Frontier.Alternative.upper','Frontier.Alternative.witness','Frontier.observe_glue'],
        'Erdos278.lp_residues':['Erdos278.lp_certificate','Frontier.Tariff.recover','Frontier.Tariff.pick',
            'Frontier.Tariff.actual','Frontier.Tariff.Selected','Frontier.Tariff.tariff',
            'Frontier.lift_complement','Frontier.limits'],
        'Frontier.Counter.gap':['Frontier.Counter.cheaper','Frontier.Counter.combined','Frontier.Counter.point',
            'Frontier.Counter.large_u','Frontier.Counter.large_z','Frontier.Partial.injection',
            'Frontier.Partial.Pass'],
        'Frontier.Partial.adequate':['Frontier.Partial.Pass','Frontier.Partial.Pull','Frontier.Relabel.load',
            'Frontier.Relabel.pay'],
        'Erdos278.frequency_answer':[
            'Erdos278.frequency_holes','Frontier.Frequency.cost','Frontier.Frequency.root',
            'Frontier.Frequency.compute','Frontier.Frequency.blend','Frontier.Frequency.stage',
            'Frontier.Frequency.start','Frontier.Frequency.prepare','Frontier.Frequency.select',
            'Frontier.Frequency.solutions','Frontier.Frequency.system','Frontier.Frequency.trials',
            'Frontier.Frequency.view','Frontier.Frequency.unscale','Frontier.Frequency.family',
            'Frontier.Frequency.list','Frontier.Frequency.Matrix','Frontier.Frequency.Constraint',
            'Frontier.Frequency.Equation','Frontier.Rays.thin','Frontier.Rays.sweep',
            'Frontier.Rays.cross','Frontier.Rays.steps','Frontier.Rays.check',
            'Frontier.Rays.candidates','Frontier.Tariff.bank','Frontier.combine'],
        'Erdos278.frequency_residues':[
            'Frontier.Frequency.witness','Frontier.Frequency.root','Frontier.Frequency.build',
            'Frontier.Frequency.choices','Frontier.Frequency.request','Frontier.Frequency.compute',
            'Frontier.Frequency.prepare','Frontier.Frequency.trials','Frontier.Frequency.view',
            'Frontier.Frequency.unscale','Frontier.Backtrack.reply','Frontier.Backtrack.adjust',
            'Frontier.Backtrack.turn','Frontier.Backtrack.finish','Frontier.Backtrack.replay',
            'Frontier.Backtrack.motions','Frontier.Hybrid.liftLow'],
        'Erdos278.frequency_maximum':[
            'Erdos278.frequency_answer','Erdos278.frequency_residues','Erdos278.frequency_certificate',
            'Erdos278.frequency_witness','Frontier.Frequency.optimal','Frontier.Frequency.construct',
            'Frontier.Frequency.solve','Frontier.Frequency.join','Frontier.Frequency.covers',
            'Frontier.Frequency.prepared','Frontier.Frequency.replace','Frontier.Frequency.return_pair',
            'Frontier.Frequency.ready','Frontier.Frequency.exists_law','Frontier.Frequency.possible',
            'Frontier.Frequency.encoded','Frontier.Frequency.form_row','Frontier.Frequency.solved',
            'Frontier.Frequency.integrity','Frontier.Frequency.respond','Frontier.Frequency.stored',
            'Frontier.Frequency.exists_reply','Frontier.Frequency.replied','Frontier.Rays.deletion',
            'Frontier.Menu.must','Frontier.Tariff.certificate','Frontier.Alternative.integral',
            'Frontier.PriceLe.many','Frontier.Orbit.lift','Frontier.limits',
            'Frontier.lift_complement','Frontier.tally_complement'],
        'Erdos278.frequency_agrees':[
            'Erdos278.frequency_answer','Frontier.Frequency.crosscheck','Frontier.Frequency.optimal',
            'Frontier.root_optimal'],
        'Frontier.Frequency.blend_size':[
            'Frontier.Frequency.count','Frontier.Frequency.bound','Frontier.Frequency.size',
            'Frontier.Frequency.trials','Frontier.Rays.deletion'],
        'Frontier.Frequency.minimum':[
            'Frontier.Frequency.solve','Frontier.Menu.property','Frontier.Menu.minimum'],
        'Frontier.Frequency.recovery':[
            'Frontier.Frequency.integrity','Frontier.Frequency.return_pair','Frontier.Menu.must',
            'Frontier.PriceLe.many'],
        'Frontier.Anchor.threshold':[
            'Frontier.Anchor.unequal','Frontier.Anchor.exchange','Frontier.Anchor.prices',
            'Frontier.Anchor.failure','Frontier.Anchor.sufficient','Frontier.Anchor.Single.frame',
            'Frontier.Anchor.winner','Frontier.Anchor.classify','Frontier.Anchor.adequate',
            'Frontier.Compact.monotone'],
        'Frontier.Anchor.maximum':[
            'Frontier.Anchor.closed','Frontier.Anchor.winner','Frontier.Anchor.classify',
            'Frontier.Anchor.meeting','Frontier.Anchor.separated','Frontier.Anchor.strict',
            'Frontier.Anchor.improve','Frontier.Anchor.distribute','Frontier.Anchor.reserve',
            'Frontier.Anchor.sheet','Frontier.Anchor.product','Frontier.Anchor.unary',
            'Frontier.Anchor.correction','Frontier.Anchor.value','Frontier.Anchor.adequate',
            'Frontier.Compact.monotone','Frontier.Orbit.factors','Frontier.limits'],
        'Frontier.Abundant.residues':[
            'Frontier.Abundant.assign','Frontier.Abundant.below','Frontier.Abundant.columns',
            'Frontier.Abundant.group','Frontier.Abundant.label','Frontier.Abundant.longRows',
            'Frontier.Abundant.shared','Frontier.Abundant.strong','Frontier.Anchor.low',
            'Frontier.rest'],
        'Frontier.Abundant.answer':[
            'Frontier.Abundant.holes','Frontier.Abundant.residues','Frontier.Anchor.formula',
            'Frontier.Anchor.letter','Frontier.Anchor.faces','Frontier.Anchor.marked',
            'Frontier.Anchor.plain','Frontier.period','Frontier.spanOf'],
        'Frontier.Abundant.correct':[
            'Frontier.Abundant.answer','Frontier.Abundant.residues','Frontier.Abundant.optimalGraph',
            'Frontier.Abundant.ranked','Frontier.Abundant.reduced','Frontier.Abundant.same_value',
            'Frontier.Anchor.equality','Frontier.Anchor.maximum','Frontier.Anchor.closed',
            'Frontier.Anchor.classify'],
        'Frontier.Abundant.separation':[
            'Frontier.Abundant.count','Frontier.Abundant.frame','Frontier.Abundant.complete',
            'Frontier.Abundant.antichain','Frontier.Abundant.decode','Frontier.Abundant.lift_ratio',
            'Frontier.Abundant.isolate','Frontier.Abundant.read_back','Frontier.Abundant.minimal',
            'Frontier.Abundant.margin','Frontier.Abundant.small_loss','Frontier.Abundant.union_bound',
            'Frontier.Anchor.maximum','Frontier.Anchor.equality','Frontier.Orbit.hear',
            'Frontier.Barrier.identify'],
        'Frontier.Scale.separation':[
            'Frontier.Scale.Example','Frontier.Scale.construct','Frontier.Scale.Design.example',
            'Frontier.Scale.Design.many_values','Frontier.Scale.Design.length','Frontier.Scale.Design.inj',
            'Frontier.Scale.Design.free','Frontier.Scale.Design.recognized','Frontier.Scale.Design.privatePart',
            'Frontier.Scale.Design.groups','Frontier.Scale.Design.large','Frontier.Scale.Design.margin',
            'Frontier.Scale.Design.upper_length','Frontier.Scale.Design.low_bits','Frontier.Scale.factors',
            'Frontier.Scale.pool','Frontier.Scale.supply','Frontier.Scale.enough',
            'Frontier.Scale.bracket','Frontier.Scale.bits','Frontier.Scale.Bracket.capacity',
            'Frontier.Barrier.many','Frontier.Abundant.count','Frontier.Abundant.frame',
            'Frontier.Abundant.correct','Frontier.Abundant.recognize','Frontier.Abundant.read_off',
            'Frontier.Abundant.recover_d','Frontier.Abundant.no_cover','Frontier.Abundant.attained_minimal',
            'Frontier.Abundant.number_densities','Frontier.Abundant.small_loss','Frontier.Abundant.isolate',
            'Frontier.Abundant.decode','Frontier.Abundant.read_word','Frontier.Abundant.ratio',
            'Frontier.Abundant.lift_ratio','Frontier.Abundant.height','Frontier.Abundant.minimal',
            'Frontier.Abundant.residue','Frontier.Abundant.union_bound','Frontier.Orbit.hear',
            'Frontier.Barrier.identify','Frontier.Anchor.maximum','Frontier.Anchor.equality'],
        'Erdos278.column_maximum':[
            'Erdos278.column_value','Frontier.Peel.greatest','Frontier.Peel.universal',
            'Frontier.Peel.wins','Frontier.Peel.trials_cover','Frontier.Peel.dominate',
            'Frontier.Peel.tree_cover','Frontier.Peel.rank_beats','Frontier.Peel.stripped',
            'Frontier.Peel.beats_join','Frontier.Peel.options_cover','Frontier.Peel.digit_cover',
            'Frontier.Peel.choices_cover','Frontier.Peel.rich_extension','Frontier.Peel.improve',
            'Frontier.Peel.finish_spec','Frontier.Peel.columns_cover','Frontier.Peel.layouts_cover',
            'Frontier.Peel.last_tip','Frontier.Peel.overlap','Frontier.Peel.recover',
            'Frontier.Compact.transfer','Frontier.Compact.within_span','Frontier.Compact.code',
            'Frontier.Compact.measure','Frontier.pack_iff','Frontier.limits'],
        'Erdos278.column_witness':[
            'Erdos278.column_value','Erdos278.column_residues','Frontier.Peel.reduced',
            'Frontier.Peel.attained','Frontier.Peel.exact_count','Frontier.Compact.measure',
            'Frontier.limits'],
        'Erdos278.column_bound':[
            'Frontier.Peel.square_bound','Frontier.Peel.trials_bound','Frontier.Peel.compressed',
            'Frontier.Peel.payment_bound','Frontier.Peel.letter_price','Frontier.Peel.block_price',
            'Frontier.Peel.cutoff_count','Frontier.Peel.candidates_size','Frontier.Peel.fuel_bound',
            'Frontier.Peel.tree_bound','Frontier.Peel.residual_budget','Frontier.Peel.options_size',
            'Frontier.Peel.local_cost','Frontier.Peel.spent','Frontier.Peel.payment',
            'Frontier.Peel.choices_size','Frontier.Peel.columns_size','Frontier.Peel.layouts_size'],
        'Erdos278.column_agrees':[
            'Erdos278.column_maximum','Erdos278.erdos_278.parts.i'],
        'Erdos278.column_value':[
            'Frontier.Peel.density','Frontier.Peel.covered','Frontier.Peel.first',
            'Frontier.Peel.trials','Frontier.Peel.candidates','Frontier.Peel.tree',
            'Frontier.Peel.join','Frontier.Peel.rank','Frontier.Peel.options',
            'Frontier.Peel.choices','Frontier.Peel.colors','Frontier.Peel.finish',
            'Frontier.Peel.Rich','Frontier.Peel.columns','Frontier.Peel.layouts',
            'Frontier.Peel.unpack','Frontier.Peel.schedule','Frontier.Peel.stages',
            'Frontier.Peel.height','Frontier.Peel.cutoff','Frontier.Peel.remain',
            'Frontier.Peel.active','Frontier.pack','Frontier.rest',
            'Frontier.Compact.volume','Frontier.period','Frontier.Compact.select',
            'Frontier.Compact.term','Frontier.Peel.Edges','Frontier.Peel.Stage',
            'Frontier.Peel.append','Frontier.Peel.depth','Frontier.Peel.digitsPerRow',
            'Frontier.Peel.free','Frontier.Peel.grid','Frontier.Peel.heavy',
            'Frontier.Peel.near','Frontier.Peel.order','Frontier.Peel.paint',
            'Frontier.Peel.radix','Frontier.Peel.raw','Frontier.Peel.read',
            'Frontier.Peel.separated','Frontier.Peel.step','Frontier.Peel.tip',
            'Frontier.Peel.weight','Frontier.low','Frontier.lowWitness',
            'Frontier.spanOf'],
        'Erdos278.column_residues':[
            'Frontier.Peel.labels','Frontier.Peel.first','Frontier.Peel.trials',
            'Frontier.Peel.candidates','Frontier.Peel.tree','Frontier.Peel.join',
            'Frontier.Peel.rank','Frontier.Peel.options','Frontier.Peel.choices',
            'Frontier.Peel.colors','Frontier.Peel.finish','Frontier.Peel.Rich',
            'Frontier.Peel.columns','Frontier.Peel.layouts','Frontier.Peel.unpack',
            'Frontier.Peel.schedule','Frontier.Peel.stages','Frontier.Peel.height',
            'Frontier.Peel.cutoff','Frontier.Peel.remain','Frontier.Peel.active',
            'Frontier.pack','Frontier.rest','Frontier.Compact.volume',
            'Frontier.period','Frontier.Compact.select','Frontier.Compact.term',
            'Frontier.Peel.Edges','Frontier.Peel.Stage','Frontier.Peel.append',
            'Frontier.Peel.depth','Frontier.Peel.digitsPerRow','Frontier.Peel.free',
            'Frontier.Peel.grid','Frontier.Peel.heavy','Frontier.Peel.near',
            'Frontier.Peel.order','Frontier.Peel.paint','Frontier.Peel.radix',
            'Frontier.Peel.raw','Frontier.Peel.read','Frontier.Peel.separated',
            'Frontier.Peel.step','Frontier.Peel.tip','Frontier.Peel.weight',
            'Frontier.low','Frontier.lowWitness','Frontier.spanOf'],
        'Frontier.Peel.uniform':[
            'Frontier.Peel.trials_cover','Frontier.Peel.trials_bound','Frontier.Peel.square_bound',
            'Frontier.Peel.tree_cover','Frontier.Peel.tree_bound','Frontier.Peel.rank_beats',
            'Frontier.Peel.columns_cover','Frontier.Peel.choices_cover'],
        'Frontier.Peel.all_samples':[
            'Frontier.Peel.expose','Frontier.Peel.samples','Frontier.Peel.tests',
            'Frontier.Peel.separate_best','Frontier.Peel.mark_meeting','Frontier.Compact.transfer'],
        'Frontier.Peel.sample_density':[
            'Frontier.Peel.fraction','Frontier.Compact.area','Frontier.spanOf',
            'Frontier.tally'],
        'Frontier.Peel.criterion':[
            'Frontier.Peel.Pairwise','Frontier.Peel.Universal','Frontier.Peel.Dominates',
            'Frontier.Peel.necessary','Frontier.Peel.expose','Frontier.Peel.two_only',
            'Frontier.Peel.tests','Frontier.Peel.weighted','Frontier.Peel.implements',
            'Frontier.Peel.separate_best','Frontier.Peel.pairs','Frontier.Compact.transfer'],
        'Frontier.Peel.shortest':[
            'Frontier.Peel.minimum_size','Frontier.Peel.suffices_all','Frontier.Peel.represented',
            'Frontier.Peel.below','Frontier.Peel.lower','Frontier.Peel.lookup_spec',
            'Frontier.Peel.necessary','Frontier.Peel.trials_universal','Frontier.Peel.trials_bound',
            'Frontier.Peel.tree_bound','Frontier.Peel.tree_cover'],
        'Frontier.Peel.identified':[
            'Frontier.Peel.basis','Frontier.Peel.sub','Frontier.Peel.below',
            'Frontier.Peel.trials_cover','Frontier.Abundant.Minimal'],
        'Frontier.Peel.sharp':[
            'Frontier.Peel.shortest','Frontier.Peel.bit_lower','Frontier.Peel.row_lower',
            'Frontier.Peel.each_value','Frontier.Peel.contains_values','Frontier.Peel.necessary',
            'Frontier.Peel.expose','Frontier.Scale.separation','Frontier.Abundant.correct'],
        'Frontier.Range.mem_densities':[
            'Frontier.Range.densities','Frontier.Range.mem_counts','Frontier.Abundant.coveredValue',
            'Frontier.Compact.measure','Frontier.Compact.count_area','Frontier.limits'],
        'Frontier.Range.mem_minimal':[
            'Frontier.Abundant.densities','Frontier.Abundant.attained_minimal','Frontier.Abundant.Minimal',
            'Frontier.Compact.measure','Frontier.limits'],
        'Frontier.Range.ceiling':[
            'Frontier.Range.minimal_sub','Frontier.Range.period_bound','Frontier.Range.orbit_bound',
            'Frontier.Range.shift','Frontier.Range.bit_product','Frontier.Compact.monotone',
            'Frontier.agree_lcm'],
        'Frontier.Range.optimal':[
            'Frontier.Range.Saturated','Frontier.Range.ceiling','Frontier.Range.rows',
            'Frontier.Range.retain','Frontier.Range.space','Frontier.Range.size_profile',
            'Frontier.Range.transfer','Frontier.Range.update_full','Frontier.Range.many',
            'Frontier.Range.hear','Frontier.Range.common_set','Frontier.Range.bundle',
            'Frontier.Range.total_loss','Frontier.Range.bad_bundles','Frontier.Range.ties_bound',
            'Frontier.Range.divisor_count','Frontier.Range.supply','Frontier.Range.cost',
            'Frontier.Range.refit','Frontier.Range.Refit.inj','Frontier.Range.Refit.free',
            'Frontier.Range.Refit.margin','Frontier.Range.Refit.recognized','Frontier.Range.Refit.close',
            'Frontier.Range.Refit.ratio','Frontier.Range.Refit.lengths','Frontier.Range.Refit.split_length',
            'Frontier.Range.Refit.row_bits','Frontier.Peel.density_bound','Frontier.Peel.each_value',
            'Frontier.Peel.shortest','Frontier.Peel.expose','Frontier.Scale.bits',
            'Frontier.Scale.construct','Frontier.Barrier.many','Frontier.Abundant.isolate',
            'Frontier.Abundant.antichain','Frontier.Abundant.read_word','Frontier.Abundant.correct',
            'Frontier.Abundant.no_cover','Frontier.Abundant.recognize','Frontier.Anchor.maximum',
            'Frontier.Anchor.equality'],
        'Frontier.Conflict.key':[
            'Frontier.Conflict.compute','Frontier.Conflict.front','Frontier.Conflict.restrict',
            'Frontier.Conflict.state','Frontier.Peel.Edges','Frontier.Peel.Rich',
            'Frontier.Peel.Stage','Frontier.Peel.active','Frontier.Peel.append',
            'Frontier.Peel.basis','Frontier.Peel.candidates','Frontier.Peel.choices',
            'Frontier.Peel.colors','Frontier.Peel.columns','Frontier.Peel.cutoff',
            'Frontier.Peel.depth','Frontier.Peel.digitsPerRow','Frontier.Peel.finish',
            'Frontier.Peel.free','Frontier.Peel.graph','Frontier.Peel.grid',
            'Frontier.Peel.heavy','Frontier.Peel.height','Frontier.Peel.join',
            'Frontier.Peel.keys','Frontier.Peel.layouts','Frontier.Peel.near',
            'Frontier.Peel.options','Frontier.Peel.order','Frontier.Peel.paint',
            'Frontier.Peel.radix','Frontier.Peel.rank','Frontier.Peel.raw',
            'Frontier.Peel.read','Frontier.Peel.remain','Frontier.Peel.schedule',
            'Frontier.Peel.separated','Frontier.Peel.stages','Frontier.Peel.step',
            'Frontier.Peel.tip','Frontier.Peel.tree','Frontier.Peel.trials',
            'Frontier.Peel.unpack','Frontier.Peel.weight','Frontier.low',
            'Frontier.lowWitness','Frontier.pack','Frontier.period',
            'Frontier.rest','Frontier.spanOf'],
        'Frontier.Conflict.restore':[
            'Frontier.Conflict.build','Frontier.Conflict.scan','Frontier.Peel.lookup',
            'Frontier.Peel.menu','Frontier.Peel.Edges','Frontier.Peel.Rich',
            'Frontier.Peel.Stage','Frontier.Peel.active','Frontier.Peel.append',
            'Frontier.Peel.basis','Frontier.Peel.candidates','Frontier.Peel.choices',
            'Frontier.Peel.colors','Frontier.Peel.columns','Frontier.Peel.cutoff',
            'Frontier.Peel.depth','Frontier.Peel.digitsPerRow','Frontier.Peel.finish',
            'Frontier.Peel.free','Frontier.Peel.graph','Frontier.Peel.grid',
            'Frontier.Peel.heavy','Frontier.Peel.height','Frontier.Peel.join',
            'Frontier.Peel.keys','Frontier.Peel.layouts','Frontier.Peel.near',
            'Frontier.Peel.options','Frontier.Peel.order','Frontier.Peel.paint',
            'Frontier.Peel.radix','Frontier.Peel.rank','Frontier.Peel.raw',
            'Frontier.Peel.read','Frontier.Peel.remain','Frontier.Peel.schedule',
            'Frontier.Peel.separated','Frontier.Peel.stages','Frontier.Peel.step',
            'Frontier.Peel.tip','Frontier.Peel.tree','Frontier.Peel.trials',
            'Frontier.Peel.unpack','Frontier.Peel.weight','Frontier.low',
            'Frontier.lowWitness','Frontier.pack','Frontier.period',
            'Frontier.rest','Frontier.spanOf'],
        'Frontier.Conflict.queries':[
            'Frontier.Conflict.Scores','Frontier.Conflict.PairTests','Frontier.Conflict.necessary',
            'Frontier.Conflict.sufficient','Frontier.Conflict.criterion','Frontier.Conflict.key_eq',
            'Frontier.Conflict.computed','Frontier.Conflict.order','Frontier.Conflict.realize',
            'Frontier.Conflict.represent','Frontier.Conflict.split','Frontier.Conflict.nested',
            'Frontier.Peel.expose','Frontier.Peel.weighted','Frontier.Peel.trials_cover',
            'Frontier.Compact.transfer'],
        'Frontier.Conflict.order':[
            'Frontier.Conflict.Better','Frontier.Conflict.Circuit','Frontier.Conflict.core',
            'Frontier.Conflict.hits_iff','Frontier.Conflict.can_avoid','Frontier.Conflict.possible_iff'],
        'Frontier.Conflict.intersect':[
            'Frontier.Conflict.compare','Frontier.Conflict.mono','Frontier.Conflict.core'],
        'Frontier.Conflict.context':[
            'Frontier.Conflict.mono','Frontier.Conflict.order'],
        'Frontier.Conflict.computed':[
            'Frontier.Conflict.front','Frontier.Conflict.under','Frontier.Conflict.mem_core',
            'Frontier.Conflict.circuit','Frontier.Conflict.minimal','Frontier.Peel.below',
            'Frontier.Peel.basis'],
        'Frontier.Conflict.transversal':[
            'Frontier.Conflict.Hits','Frontier.Conflict.Circuit','Frontier.Conflict.front',
            'Frontier.Conflict.hits_iff','Frontier.Conflict.minimal'],
        'Frontier.Conflict.dual':[
            'Frontier.Conflict.Tests','Frontier.Conflict.Circuit','Frontier.Conflict.tests_iff',
            'Frontier.Conflict.under'],
        'Frontier.Conflict.simultaneous':[
            'Frontier.Conflict.restored','Frontier.Conflict.detected','Frontier.Conflict.criterion',
            'Frontier.Conflict.restore','Frontier.Conflict.scan','Frontier.Conflict.realize',
            'Frontier.Conflict.under','Frontier.Peel.menu','Frontier.Peel.weighted',
            'Frontier.Peel.joint'],
        'Frontier.Conflict.trim_exact':[
            'Frontier.Conflict.delete','Frontier.Conflict.mem_trim','Frontier.Peel.finish_spec',
            'Frontier.Peel.keep','Frontier.Conflict.trim','Frontier.Conflict.compare',
            'Frontier.Peel.finish','Frontier.Peel.paint'],
        'Frontier.Conflict.fixed_iff':[
            'Frontier.Conflict.state','Frontier.Conflict.split','Frontier.Conflict.nested'],
        'Frontier.Conflict.fewer':[
            'Frontier.Conflict.add_columns','Frontier.Conflict.core'],
        'Frontier.Conflict.strict_example':[
            'Frontier.Conflict.queries','Frontier.Conflict.offset','Frontier.Conflict.two',
            'Frontier.Conflict.frozen_loss','Frontier.Conflict.free_pair','Frontier.Peel.fraction'],
        'Frontier.Six.inevitable_iff':[
            'Frontier.Six.inevitable','Frontier.Six.cheap','Frontier.Six.pair',
            'Frontier.Conflict.Circuit','Frontier.Conflict.circuit'],
        'Frontier.Six.certificate':[
            'Frontier.Six.paid','Frontier.Six.meeting','Frontier.Six.cost',
            'Frontier.Six.lone','Frontier.Six.forced_cost','Frontier.Six.overlap',
            'Frontier.Six.actual','Frontier.Six.reduced','Frontier.Six.attainable',
            'Frontier.Six.hits_all','Frontier.Six.Only','Frontier.Six.cap',
            'Frontier.Peel.sample_density','Frontier.limits','Frontier.Compact.intersection'],
        'Frontier.Six.common_price':[
            'Frontier.Six.common_bound','Frontier.Six.peak','Frontier.Six.certificate',
            'Frontier.Six.common_labels','Frontier.Six.place','Frontier.Six.place_inj',
            'Frontier.Six.actual'],
        'Frontier.Six.one':[
            'Frontier.Six.label_lt','Frontier.Six.label_fits','Frontier.Six.unique',
            'Frontier.Six.label_eq','Frontier.Six.place','Frontier.Six.place_inj',
            'Frontier.Conflict.Fits'],
        'Frontier.Six.replacement':[
            'Frontier.Six.clique','Frontier.Six.upper_key','Frontier.Six.lower_key',
            'Frontier.Conflict.criterion','Frontier.Conflict.key'],
        'Frontier.Six.characterize':[
            'Frontier.Six.adaptive_iff','Frontier.Six.balanced','Frontier.Six.unique_side',
            'Frontier.Six.forced','Frontier.Six.unavoidable','Frontier.Six.Adaptive',
            'Frontier.Six.Pairs','Frontier.Six.Cover','Frontier.Six.blocks',
            'Frontier.Six.preserves','Frontier.Six.implements','Frontier.Peel.expose'],
        'Frontier.Six.quantifiers':[
            'Frontier.Six.Fixed','Frontier.Six.fixed_minimum','Frontier.Six.fixed_iff',
            'Frontier.Six.replacement','Frontier.Six.clique','Frontier.Six.exponential',
            'Frontier.Six.upper','Frontier.Six.lower','Frontier.Six.characterize',
            'Frontier.Six.six','Frontier.Six.halves','Frontier.Six.small_cover',
            'Frontier.Six.decoded','Frontier.Six.need_six','Frontier.Six.two_blocks',
            'Frontier.Six.point_two','Frontier.Six.crossing','Frontier.Six.rectangle_bound',
            'Frontier.Conflict.necessary','Frontier.Conflict.sufficient'],
        'Frontier.Six.family':[
            'Frontier.Six.distinct','Frontier.Six.Shape','Frontier.Six.peak_exists',
            'Frontier.Six.common_price','Frontier.Six.quantifiers','Frontier.Six.certificate',
            'Frontier.Six.fixed_minimum','Frontier.Six.need_six','Frontier.Scale.supply'],
        'Erdos278.bag_maximum':[
            'Erdos278.bag_ready','Erdos278.bag_value','Frontier.Bags.greatest',
            'Frontier.Bags.bound','Frontier.Bags.output','Frontier.Bags.witness',
            'Frontier.Bags.complete','Frontier.Bags.sound','Frontier.Bags.available',
            'Frontier.Sieve.exact_lift','Frontier.Sieve.counted','Frontier.Sieve.upper',
            'Frontier.Compact.transfer','Frontier.Compact.measure','Frontier.limits'],
        'Erdos278.bag_witness':[
            'Erdos278.bag_ready','Erdos278.bag_residues','Erdos278.bag_value',
            'Frontier.Bags.witness','Frontier.Bags.attained','Frontier.Bags.output',
            'Frontier.Bags.labels','Frontier.Bags.sound','Frontier.Bags.repainted',
            'Frontier.Sieve.small_lift','Frontier.Sieve.counted','Frontier.limits'],
        'Erdos278.bag_bound':[
            'Erdos278.bag_plan','Frontier.Bags.ready','Frontier.Bags.entries',
            'Frontier.Bags.bottom_up','Frontier.Bags.linear_table','Frontier.Bags.linear',
            'Frontier.Bags.induced','Frontier.Bags.exact_length','Frontier.Bags.size'],
        'Erdos278.bag_agrees':[
            'Erdos278.bag_maximum','Erdos278.erdos_278.parts.i'],
        'Frontier.Sieve.fresh':[
            'Frontier.Sieve.trial','Frontier.Sieve.safe','Frontier.Sieve.loose',
            'Frontier.Sieve.edge'],
        'Frontier.Sieve.exact_lift':[
            'Frontier.Sieve.final_state','Frontier.Sieve.finished','Frontier.Sieve.repair',
            'Frontier.Sieve.at_row','Frontier.Sieve.holds','Frontier.Sieve.turn_avoids',
            'Frontier.Sieve.fresh','Frontier.Conflict.same','Frontier.Sieve.lift'],
        'Frontier.Sieve.stable':[
            'Frontier.Sieve.finished','Frontier.Sieve.preserved','Frontier.Sieve.mono',
            'Frontier.Sieve.net','Frontier.Sieve.moves'],
        'Frontier.Sieve.common':[
            'Frontier.Sieve.stable','Frontier.Sieve.bounded','Frontier.Sieve.height_le',
            'Frontier.Sieve.decay','Frontier.Sieve.half','Frontier.Sieve.many',
            'Frontier.Sieve.prime_le','Frontier.Sieve.level_count','Frontier.Sieve.limited',
            'Frontier.Sieve.blocked','Frontier.Sieve.Thin'],
        'Frontier.Sieve.contains_core':[
            'Frontier.Conflict.order','Frontier.Sieve.exact_lift'],
        'Frontier.Sieve.counted':[
            'Frontier.Sieve.part','Frontier.Sieve.price','Frontier.Sieve.exact_lift',
            'Frontier.Compact.count_volume'],
        'Frontier.Sieve.upper':[
            'Frontier.Sieve.counted','Frontier.Sieve.improves','Frontier.Compact.transfer',
            'Frontier.Compact.measure'],
        'Frontier.Bags.available':[
            'Frontier.Bags.write','Frontier.Bags.decode','Frontier.Bags.encoded',
            'Frontier.Bags.faithful','Frontier.Bags.all_powers','Frontier.Bags.digit'],
        'Frontier.Bags.repainted':[
            'Frontier.Bags.repaint','Frontier.Bags.maps_letter','Frontier.Bags.maps',
            'Frontier.Bags.injective','Frontier.Bags.moving','Frontier.Bags.translated',
            'Frontier.Bags.all_powers'],
        'Frontier.Bags.complete':[
            'Frontier.Bags.available','Frontier.Bags.same_cost','Frontier.Bags.wins',
            'Frontier.Bags.query','Frontier.Bags.cost_join'],
        'Frontier.Bags.sound':[
            'Frontier.Bags.back','Frontier.Bags.child','Frontier.Bags.merged',
            'Frontier.Bags.literal','Frontier.Bags.repainted','Frontier.Bags.complete',
            'Frontier.Bags.change'],
        'Frontier.Bags.sparse':[
            'Frontier.Bags.owner','Frontier.Sieve.Thin','Frontier.Bags.few'],
        'Frontier.Bags.ready':[
            'Frontier.Bags.built','Frontier.Bags.planted','Frontier.Bags.collected',
            'Frontier.Bags.build','Frontier.Bags.fill','Frontier.Bags.induced'],
        'Frontier.Bags.ordered':[
            'Frontier.Bags.ready','Frontier.Bags.entries','Frontier.Bags.bound',
            'Frontier.Bags.covered','Frontier.Bags.enough','Frontier.Bags.sparse',
            'Frontier.Sieve.common','Frontier.Bags.sound','Frontier.Bags.complete',
            'Frontier.Bags.linear'],
        'Frontier.Bags.false_subtraction':[
            'Frontier.Bags.locals','Frontier.Bags.joined','Frontier.Bags.no_loss',
            'Frontier.Bags.first_three','Frontier.Six.paid','Frontier.Six.common_bound'],
        'Frontier.Bags.incompatible':[
            'Frontier.Six.meeting','Frontier.Bags.left3','Frontier.Bags.right3'],
        'Frontier.Bags.Cycle.same':[
            'Frontier.Bags.bound_clear','Frontier.Bags.Cycle.clear_left','Frontier.Bags.Cycle.clear_right',
            'Frontier.Bags.Equal'],
        'Frontier.Bags.Cycle.compared':[
            'Frontier.Bags.Cycle.same','Frontier.Bags.Cycle.inevitable_pair','Frontier.Six.paid',
            'Frontier.Bags.Cycle.x','Frontier.Bags.Cycle.y'],
        'Frontier.Paths.possible':[
            'Frontier.Paths.Segment.forced','Frontier.Paths.Coherent.finish','Frontier.Paths.Coherent.pin',
            'Frontier.Paths.Coherent.insert','Frontier.Compact.simultaneous','Frontier.Paths.Link.reverse',
            'Frontier.Paths.Link.through','Frontier.Paths.Segment.suffix'],
        'Frontier.Paths.exact':[
            'Frontier.Paths.criterion','Frontier.Paths.distribution','Frontier.Paths.equal_key',
            'Frontier.Paths.schedule','Frontier.Paths.test_positive','Frontier.Paths.possible',
            'Frontier.Paths.Segment.probe','Frontier.Paths.Test.counts','Frontier.Paths.carry',
            'Frontier.Paths.divide','Frontier.Paths.multiplicity'],
        'Frontier.Paths.coarsest':[
            'Frontier.Paths.equal_key','Frontier.Paths.criterion','Frontier.Paths.Segment.probe'],
        'Frontier.Paths.order':[
            'Frontier.Paths.add_meetings','Frontier.Paths.read','Frontier.Paths.Segment.probe',
            'Frontier.Paths.possible'],
        'Frontier.Paths.lower_exact':[
            'Frontier.Paths.order','Frontier.Paths.equal_below','Frontier.Paths.penalize',
            'Frontier.Paths.lower','Frontier.Peel.separate_best'],
        'Frontier.Paths.upper_order':[
            'Frontier.Paths.feasible','Frontier.Paths.higher','Frontier.Paths.reward',
            'Frontier.Peel.separate_best'],
        'Frontier.Paths.interchangeable':[
            'Frontier.Paths.constrained','Frontier.Paths.price_eq','Frontier.Paths.price_le',
            'Frontier.Paths.Test.swap','Frontier.Paths.criterion','Frontier.Bags.sound',
            'Frontier.Bags.query','Frontier.Bags.complete'],
        'Frontier.Paths.answer':[
            'Frontier.Paths.volume_eq','Frontier.Paths.table_eq','Frontier.Paths.lookup_eq',
            'Frontier.Paths.criterion','Frontier.Paths.Test.swap','Frontier.Bags.sound',
            'Frontier.Bags.complete','Frontier.Sieve.exact_lift','Frontier.Sieve.counted',
            'Frontier.Bags.covered','Frontier.Bags.bound'],
        'Frontier.Paths.admissible_key':[
            'Frontier.Paths.equal_key','Frontier.Paths.controls','Frontier.Paths.Segment.ends_dvd'],
        'Frontier.Paths.admissible_row':[
            'Frontier.Paths.least','Frontier.Paths.periodAt','Frontier.Paths.controls',
            'Frontier.Paths.Segment.ends_dvd'],
        'Frontier.Paths.Example.strict':[
            'Frontier.Paths.Example.clear','Frontier.Paths.higher','Frontier.Paths.equal_key',
            'Frontier.Paths.Segment'],
        'Frontier.Paths.Example.detour':[
            'Frontier.Paths.Example.switched','Frontier.Paths.exact','Frontier.Paths.byRow',
            'Frontier.Paths.byKey'],
        'Frontier.Cuts.Model.bounds':[
            'Frontier.Cuts.Model.counts','Frontier.Cuts.Model.domain','Frontier.Cuts.local_counts',
            'Frontier.Cuts.single_sum','Frontier.Cuts.union_sum','Frontier.Cuts.Model.pair_sum',
            'Frontier.Cuts.Model.solo_sum'],
        'Frontier.Cuts.Model.precision':[
            'Frontier.Cuts.Model.third','Frontier.Cuts.Model.discard','Frontier.Cuts.Model.triple_span',
            'Frontier.Cuts.Model.pair','Frontier.Cuts.close','Frontier.Cuts.collective',
            'Frontier.Six.overlap'],
        'Frontier.Cuts.Model.round':[
            'Frontier.Cuts.Model.down','Frontier.Cuts.Model.up','Frontier.Cuts.Model.precision',
            'Frontier.Cuts.Model.bounds','Frontier.Cuts.Model.improve','Frontier.Compact.transfer',
            'Frontier.Cuts.score','Frontier.Cuts.uncut'],
        'Frontier.Cuts.construct':[
            'Frontier.Cuts.length','Frontier.Cuts.lengthBound','Frontier.Cuts.seed',
            'Frontier.Cuts.initial','Frontier.Cuts.shift','Frontier.Cuts.big',
            'Frontier.Cuts.distinct','Frontier.Cuts.adjacent','Frontier.Cuts.far',
            'Frontier.Cuts.gcd_shift','Frontier.Cuts.move'],
        'Frontier.Cuts.Model.solve':[
            'Frontier.Cuts.Model.answer','Frontier.Cuts.Model.reindex','Frontier.Cuts.Model.pull',
            'Frontier.Cuts.Model.round','Frontier.Cuts.maximum','Frontier.Cuts.split',
            'Frontier.Cuts.every','Frontier.Cuts.decode','Frontier.Six.reduced',
            'Frontier.Six.actual'],
        'Frontier.Cuts.reduction':[
            'Frontier.Cuts.encode','Frontier.Cuts.construct','Frontier.Cuts.Model.solve',
            'Frontier.Cuts.Model.round','Erdos278.bag_maximum','Erdos278.bag_witness',
            'Frontier.Cuts.across','Frontier.Cuts.size'],
        'Frontier.Cuts.core':[
            'Frontier.Cuts.construct','Frontier.Cuts.survives','Frontier.Cuts.retained',
            'Frontier.Cuts.avoid','Frontier.Sieve.stable','Frontier.Sieve.level_count',
            'Frontier.Sieve.limited','Frontier.Sieve.small'],
        'Frontier.Cuts.realizes':[
            'Frontier.Cuts.core','Frontier.Cuts.construct','Frontier.Scale.supply'],
        'Erdos278.bag_value':[
            'Erdos278.bag_plan','Frontier.Bags.Book','Frontier.Bags.Item',
            'Frontier.Bags.Notes','Frontier.Bags.Tree','Frontier.Bags.ask',
            'Frontier.Bags.bag','Frontier.Bags.best','Frontier.Bags.build',
            'Frontier.Bags.chosen','Frontier.Bags.combine','Frontier.Bags.containsSet',
            'Frontier.Bags.decode','Frontier.Bags.density','Frontier.Bags.fill',
            'Frontier.Bags.generate','Frontier.Bags.grid','Frontier.Bags.links',
            'Frontier.Bags.localWord','Frontier.Bags.matchOn','Frontier.Bags.notesAt',
            'Frontier.Bags.plan','Frontier.Bags.plant','Frontier.Bags.row',
            'Frontier.Bags.symbol','Frontier.Bags.takeAt','Frontier.Bags.value',
            'Frontier.Bags.volume','Frontier.Bags.width','Frontier.Bags.within',
            'Frontier.Bags.word','Frontier.Compact.select','Frontier.Compact.term',
            'Frontier.Orbit.label','Frontier.Peel.Edges','Frontier.Peel.height',
            'Frontier.Peel.near','Frontier.Sieve.alphabet','Frontier.Sieve.bits',
            'Frontier.Sieve.depthBound','Frontier.Sieve.edge','Frontier.Sieve.erase',
            'Frontier.Sieve.firstMove','Frontier.Sieve.keep','Frontier.Sieve.loose',
            'Frontier.Sieve.moves','Frontier.Sieve.net','Frontier.Sieve.part',
            'Frontier.Sieve.result','Frontier.Sieve.run','Frontier.Sieve.safe',
            'Frontier.Sieve.select','Frontier.Sieve.step','Frontier.Sieve.stride',
            'Frontier.Sieve.sumOn','Frontier.Sieve.trial','Frontier.Sieve.turn',
            'Frontier.period','Frontier.spanOf'],
        'Erdos278.bag_residues':[
            'Erdos278.bag_plan','Frontier.Bags.Book','Frontier.Bags.Item',
            'Frontier.Bags.Notes','Frontier.Bags.Read','Frontier.Bags.Tree',
            'Frontier.Bags.ask','Frontier.Bags.back','Frontier.Bags.bag',
            'Frontier.Bags.best','Frontier.Bags.build','Frontier.Bags.chosen',
            'Frontier.Bags.combine','Frontier.Bags.containsSet','Frontier.Bags.decode',
            'Frontier.Bags.descend','Frontier.Bags.fill','Frontier.Bags.generate',
            'Frontier.Bags.grid','Frontier.Bags.group','Frontier.Bags.labels',
            'Frontier.Bags.letter','Frontier.Bags.links','Frontier.Bags.localWord',
            'Frontier.Bags.matchOn','Frontier.Bags.merge','Frontier.Bags.notesAt',
            'Frontier.Bags.output','Frontier.Bags.permute','Frontier.Bags.plan',
            'Frontier.Bags.plant','Frontier.Bags.readAt','Frontier.Bags.recode',
            'Frontier.Bags.rename','Frontier.Bags.repaint','Frontier.Bags.reword',
            'Frontier.Bags.row','Frontier.Bags.scope','Frontier.Bags.symbol',
            'Frontier.Bags.takeAt','Frontier.Bags.value','Frontier.Bags.width',
            'Frontier.Bags.within','Frontier.Bags.word','Frontier.Compact.select',
            'Frontier.Compact.term','Frontier.Orbit.label','Frontier.Peel.Edges',
            'Frontier.Peel.height','Frontier.Peel.near','Frontier.Sieve.alphabet',
            'Frontier.Sieve.bits','Frontier.Sieve.depthBound','Frontier.Sieve.edge',
            'Frontier.Sieve.erase','Frontier.Sieve.firstMove','Frontier.Sieve.keep',
            'Frontier.Sieve.lift','Frontier.Sieve.loose','Frontier.Sieve.moves',
            'Frontier.Sieve.net','Frontier.Sieve.part','Frontier.Sieve.result',
            'Frontier.Sieve.run','Frontier.Sieve.safe','Frontier.Sieve.select',
            'Frontier.Sieve.step','Frontier.Sieve.stride','Frontier.Sieve.sumOn',
            'Frontier.Sieve.trial','Frontier.Sieve.turn','Frontier.period',
            'Frontier.spanOf'],
        'Frontier.Sieve.net':[
            'Frontier.Peel.Edges','Frontier.Peel.height','Frontier.Peel.near',
            'Frontier.Sieve.alphabet','Frontier.Sieve.edge','Frontier.Sieve.erase',
            'Frontier.Sieve.firstMove','Frontier.Sieve.keep','Frontier.Sieve.loose',
            'Frontier.Sieve.moves','Frontier.Sieve.result','Frontier.Sieve.run',
            'Frontier.Sieve.safe','Frontier.Sieve.select','Frontier.Sieve.step',
            'Frontier.Sieve.stride','Frontier.Sieve.trial','Frontier.Sieve.turn',
            'Frontier.period','Frontier.spanOf'],
        'Frontier.Paths.key':[
            'Frontier.Paths.Arc','Frontier.Paths.direct','Frontier.Paths.good',
            'Frontier.Paths.rounds','Frontier.Paths.tests','Frontier.Peel.Edges',
            'Frontier.Sieve.edge','Frontier.spanOf'],
        'Frontier.Cuts.size':[
            'Frontier.Cuts.edges','Frontier.Cuts.mass','Frontier.Cuts.score'],
        'Frontier.Cuts.decode':[
            'Frontier.Cuts.input','Frontier.Cuts.row','Frontier.Cuts.side',
            'Frontier.reduce'],
        'Frontier.Paths.table':[
            'Frontier.Bags.Book','Frontier.Bags.Item','Frontier.Bags.Notes',
            'Frontier.Bags.Tree','Frontier.Bags.bag','Frontier.Bags.best',
            'Frontier.Bags.combine','Frontier.Bags.decode','Frontier.Bags.generate',
            'Frontier.Bags.localWord','Frontier.Bags.notesAt','Frontier.Bags.symbol',
            'Frontier.Bags.terms','Frontier.Bags.value','Frontier.Bags.word',
            'Frontier.Compact.select','Frontier.Compact.term','Frontier.Paths.Rule',
            'Frontier.Paths.comparisons','Frontier.Paths.lookup','Frontier.Peel.Edges',
            'Frontier.Sieve.part','Frontier.Sieve.sumOn','Frontier.spanOf'],
        'Frontier.First.result':['Frontier.First.exact_tree']}
    if 'Erdos278.agrees_with_cb4b2f8' in roots:
        essential['Erdos278.agrees_with_cb4b2f8']=[PRINCIPAL[0],'Erdos278.erdos_278_max']
    summary={}
    for n,must in essential.items():
        seen=closure([n],adj)
        check(set(must)<=seen,f'unreached dependencies of {n}: {set(must)-seen}')
        if n!='Erdos278.agrees_with_cb4b2f8':
            check(all(nodes[d][1].split('.')[0] not in {'Erdos278','Interface','Legacy','FormalConjectures'} for d in seen),
                  'foreign dependency in '+n)
        if (n.startswith(('Frontier.Peel.','Frontier.Range.','Frontier.Conflict.','Frontier.Six.',
                          'Frontier.Sieve.','Frontier.Bags.','Frontier.Paths.','Frontier.Cuts.',
                          'Erdos278.bag_','Erdos278.column_'))
                and n not in ('Erdos278.column_agrees','Erdos278.bag_agrees')):
            check(not {'Frontier.table','Frontier.root_optimal','Frontier.certificate',
                       'Frontier.Compact.sparse','Frontier.Compact.generate','Frontier.Frequency.solve',
                       'Frontier.Rays.numeric','Frontier.Backtrack.build','Erdos278.erdos_278.parts.i.answer'} & seen,
                  'unexpected table or alternative algorithm in '+n)
        if n.startswith(('Frontier.Sieve.','Frontier.Bags.','Frontier.Paths.','Frontier.Cuts.',
                         'Erdos278.bag_')) and n!='Erdos278.bag_agrees':
            check(not {'Erdos278.column_value','Frontier.Peel.trials'} & seen,
                  'unexpected column solver in '+n)
        if n.startswith('Erdos278.bag_') and n!='Erdos278.bag_agrees':
            check(not any(d.startswith(('Frontier.Paths.','Frontier.Cuts.')) for d in seen),
                  'unexpected path or cut dependency in '+n)
        if n in ('Erdos278.bag_value','Erdos278.bag_residues','Frontier.Sieve.net',
                 'Frontier.Paths.key','Frontier.Paths.table','Frontier.Cuts.size','Frontier.Cuts.decode'):
            same(must+[n],set(roots)&seen,'arithmetic of '+n)
            # Two CRT side proofs (prime powers are nonzero) use the Nat instance
            # whose lattice foundations mention IsGreatest via IsGLB. Every path
            # to that name must cross one of these two specific instance edges.
            numerical=adj.copy()
            for src in ('Frontier.Bags.combine._proof_1','Frontier.Bags.recode._proof_1'):
                numerical[src]=adj[src]-{'Nat.instStarOrderedRing'}
            check('IsGreatest' not in closure([n],numerical),'order target in '+n)
            check(not {'Frontier.count','Frontier.Paths.multiplicity',
                       'Frontier.Paths.responses','Frontier.Conflict.core','Frontier.greatest',
                       'Frontier.Compact.volume','Frontier.Peel.joint'} & seen,'unexpected input to '+n)
        if n in ('Erdos278.bag_value','Erdos278.bag_bound'):
            check(not {'Frontier.Bags.labels','Frontier.Bags.back'} & seen,'reconstruction in '+n)
        if n=='Erdos278.bag_bound':
            check(not {'Frontier.Bags.chosen','Frontier.Bags.covered'} & seen,'optimization in '+n)
        if n in ('Erdos278.column_value','Erdos278.column_residues'):
            same(must+[n],set(roots)&seen,'arithmetic of '+n)
            check(not {'IsGreatest','Frontier.profile','Frontier.count','Frontier.clear','Frontier.Peel.Universal',
                       'Frontier.Abundant.values','Frontier.Abundant.densities'} & seen,'unexpected input to '+n)
        if n in ('Frontier.Conflict.key','Frontier.Conflict.restore'):
            same(must+[n],set(roots)&seen,'arithmetic of '+n)
            check(not {'IsGreatest','Frontier.Peel.joint','Frontier.Peel.fraction',
                       'Frontier.Conflict.Circuit','Frontier.Conflict.core','Frontier.Conflict.Scores',
                       'Frontier.count','Frontier.Compact.volume'} & seen,'unexpected input to '+n)
        if n in ('Erdos278.column_bound','Frontier.Peel.uniform'):
            check(not {'Frontier.Peel.first','Frontier.Compact.volume','Frontier.Compact.transfer',
                       'Frontier.Peel.fraction','Frontier.limits'} & seen,'scoring dependency in '+n)
        if n in ('Frontier.Route.first_safe','Frontier.Route.by_flips'):
            check(not {'Frontier.Compact.transfer','Frontier.common_le'} & seen,
                  'unexpected lower bound dependency')
        if n in ('Erdos278.sparse_maximum','Erdos278.short_residues','Erdos278.covered_in_period',
                 'Frontier.Hybrid.covers'):
            check(not {'Frontier.table','Frontier.root_optimal','Frontier.certificate',
                       'Erdos278.erdos_278.parts.i.answer'} & seen,'unexpected table dependency')
        if n in ('Erdos278.erdos_278.parts.i.answer','Erdos278.residues'):
            check(not {'Frontier.Compact.sparse','Frontier.Compact.numerator'} & seen,
                  'unexpected compact dependency')
        if n in ('Erdos278.erdos_278.parts.i.answer','Erdos278.residues',
                 'Erdos278.short_residues','Erdos278.covered_in_period'):
            check(not {'IsGreatest','Frontier.greatest','Frontier.certificate','Frontier.count'} & seen,
                  'unexpected value dependency')
        if n in ('Erdos278.ray_answer','Erdos278.ray_residues','Erdos278.ray_maximum'):
            check(not {'Frontier.table','Frontier.root_optimal','Frontier.certificate',
                       'Frontier.Compact.sparse','Frontier.Relax.merge','Frontier.finite_prices',
                       'Erdos278.erdos_278.parts.i.answer'} & seen,'ray proof independence')
        if n in ('Erdos278.ray_answer','Erdos278.ray_residues'):
            check(not {'IsGreatest','Frontier.greatest','Frontier.profile','Frontier.count',
                       'Frontier.PriceLe','Frontier.Menu.Basis','Frontier.Menu.universeOf',
                       'Frontier.MinimumHoles','Frontier.holes'} & seen,'non-numeric ray input')
        if n in ('Erdos278.frequency_answer','Erdos278.frequency_residues','Erdos278.frequency_maximum',
                 'Frontier.Anchor.threshold','Frontier.Anchor.maximum','Frontier.Abundant.correct',
                 'Frontier.Abundant.separation','Frontier.Scale.separation'):
            check(not {'Frontier.table','Frontier.root_optimal','Frontier.certificate',
                       'Frontier.Compact.sparse','Frontier.Relax.merge','Frontier.finite_prices',
                       'Frontier.Rays.grid','Frontier.Rays.numeric','Frontier.Backtrack.build',
                       'Erdos278.erdos_278.parts.i.answer'} & seen,'unexpected path in '+n)
        if n in ('Erdos278.frequency_answer','Erdos278.frequency_residues',
                 'Frontier.Abundant.answer','Frontier.Abundant.residues'):
            check(not {'IsGreatest','Frontier.greatest','Frontier.profile','Frontier.count',
                       'Frontier.PriceLe','Frontier.Menu.Basis','Frontier.Menu.universeOf',
                       'Frontier.MinimumHoles','Frontier.holes','Frontier.clear','Frontier.Anchor.Optimal',
                       'Frontier.Abundant.values','Frontier.Abundant.densities'} & seen,'unexpected input to '+n)
        if n in ('Frontier.Abundant.residues','Frontier.Abundant.answer'):
            allowed=set(essential['Frontier.Abundant.residues'])|{'Frontier.Abundant.residues'}
            if n=='Frontier.Abundant.answer':
                allowed.update(must+[n])
            same(allowed,set(roots)&seen,'arithmetic of '+n)
        summary[n]={'nodes':len(seen),'required':must,
                    'project_roots':sorted(set(roots)&seen)}
    with (folder/'reverse.tsv').open("x") as f:
        for name in sorted(rev):
            for user in sorted(rev[name]):
                f.write(name+'\t'+user+'\n')
    report(logs/'closure.json',dict(roots=len(roots),declarations=len(nodes),edges=lines,
          kinds=dict(Counter(k for k,m in nodes.values())),details=summary))
    return nodes
