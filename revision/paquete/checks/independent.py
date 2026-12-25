"""Fresh builds of lean4export and Nanoda, with full name reconciliation.
These are additional controls, separate from the proof imports."""
from pathlib import Path
import json, os, re, shutil
from ledger import check, same, sha, ALLOWED
from harness import simple, run, pinned, report, ENV
from controls import PRINCIPAL, WITNESS

TOOLS={
  'lean4export': ('https://github.com/leanprover/lean4export','076e8e57707e813375e8f9da8bf989799ace9680'),
  'nanoda_lib': ('https://github.com/ammkrn/nanoda_lib','7aa17cf6d5aca6a298db935f5a317076db2d1e25')}
PRINT=PRINCIPAL+[WITNESS,'Frontier.certificate','Frontier.root_optimal',
                 'Frontier.tails_iff','Frontier.reoptimized_distinct_iff','Frontier.Barrier.profile_barrier',
                 'Erdos278.sparse_maximum','Erdos278.sparse_witness','Frontier.Compact.transfer',
                 'Frontier.Barrier.sharp','Frontier.Forcing.prescribed','Frontier.Forcing.exact_menu',
                 'Frontier.distinct_two_iff','Frontier.Family.distinct_counts','Frontier.Masks.counterexample',
                 'Frontier.Route.to_complete','Frontier.Route.first_safe',
                 'Frontier.Cut.product_iff','Frontier.Cut.universal_iff','Frontier.Layer.unbounded',
                 'Frontier.Glue.levels_iff','Frontier.Glue.visible_lock','Frontier.Difference.decide_iff',
                 'Frontier.Layered.same_vectors','Frontier.Hybrid.same_vectors','Frontier.Hybrid.work',
                 'Frontier.Packing.cover','Frontier.Packing.arbitrary','Frontier.Packing.exact_sets',
                 'Frontier.Menu.property','Frontier.Menu.physical','Frontier.Menu.exists_basis',
                 'Frontier.Orbit.motion_iff','Frontier.Orbit.canonical','Frontier.Orbit.rule',
                 'Frontier.Orbit.width','Frontier.Orbit.join','Frontier.Orbit.two',
                 'Frontier.Prescribe.universal','Frontier.Prescribe.graphs','Frontier.Frozen.exact',
                 'Frontier.Frozen.Four.actual','Frontier.Frozen.Four.canonical_good',
                 'Frontier.Reserve.supply','Frontier.Balance.force','Frontier.Balance.physical',
                 'Frontier.Seal.extend','Frontier.Seal.prescribe','Frontier.Seal.graphs',
            'Erdos278.ray_maximum','Erdos278.ray_agrees','Frontier.Rays.count_checks',
            'Frontier.Rays.minimum','Frontier.Rays.fuse_size','Frontier.Rays.recovery',
            'Frontier.Relax.recovery','Erdos278.lp_maximum','Erdos278.lp_residues',
            'Frontier.Counter.gap','Frontier.Partial.adequate','Erdos278.ray_certificate',
            'Erdos278.ray_witness','Erdos278.lp_certificate','Frontier.Backtrack.construct',
            'Frontier.Rays.solve','Frontier.Rays.basis','Frontier.Rays.integral',
            'Frontier.Rays.test','Frontier.Tariff.optimum','Frontier.Tariff.iff_exact',
            'Frontier.Alternative.iff_mix',
            'Erdos278.frequency_maximum','Erdos278.frequency_witness','Erdos278.frequency_certificate',
            'Erdos278.frequency_agrees','Frontier.Frequency.join','Frontier.Frequency.recovery',
            'Frontier.Frequency.minimum','Frontier.Frequency.blend_size','Frontier.Frequency.possible',
            'Frontier.Frequency.solve','Frontier.Frequency.construct','Frontier.Frequency.integrity',
            'Frontier.Anchor.maximum','Frontier.Anchor.equality','Frontier.Anchor.threshold',
            'Frontier.Anchor.failure','Frontier.Anchor.classify','Frontier.Anchor.separated',
            'Frontier.Abundant.antichain','Frontier.Abundant.separation','Frontier.Abundant.decode',
            'Frontier.Abundant.correct','Frontier.Abundant.no_cover','Frontier.Abundant.read_off',
            'Frontier.Scale.Design.length','Frontier.Scale.Design.many_values','Frontier.Scale.construct',
            'Frontier.Scale.separation',
             'Erdos278.column_maximum','Erdos278.column_witness',
             'Erdos278.column_bound','Frontier.Peel.criterion',
             'Frontier.Peel.shortest','Frontier.Peel.sharp',
             'Frontier.Range.ceiling','Frontier.Range.optimal',
             'Frontier.Peel.uniform','Frontier.Peel.rich_extension',
             'Frontier.Peel.choices_cover','Frontier.Peel.columns_cover',
             'Frontier.Peel.tree_cover','Frontier.Peel.tree_bound',
             'Frontier.Peel.sample_density','Frontier.Peel.expose',
             'Frontier.Peel.all_samples','Frontier.Peel.represented',
             'Frontier.Peel.identified','Frontier.Peel.once',
             'Frontier.Range.mem_densities','Frontier.Range.mem_minimal',
             'Frontier.Range.orbit_bound','Frontier.Range.bundle',
             'Frontier.Range.common_set','Frontier.Range.transfer',
             'Frontier.Range.retain','Frontier.Range.Refit.split_length',
             'Frontier.Range.Refit.ratio',
             'Frontier.Conflict.queries','Frontier.Conflict.computed',
             'Frontier.Conflict.simultaneous','Frontier.Conflict.strict_example',
             'Frontier.Conflict.trim_exact','Frontier.Six.certificate',
             'Frontier.Six.common_price','Frontier.Six.quantifiers',
             'Frontier.Six.family','Frontier.Conflict.order',
             'Frontier.Conflict.compare','Frontier.Conflict.intersect',
             'Frontier.Conflict.context','Frontier.Conflict.least',
             'Frontier.Conflict.transversal','Frontier.Conflict.dual',
             'Frontier.Conflict.split','Frontier.Conflict.realize',
             'Frontier.Conflict.key_eq','Frontier.Conflict.restored',
             'Frontier.Conflict.fixed_iff','Frontier.Conflict.degree',
             'Frontier.Six.one','Frontier.Six.clique',
             'Frontier.Six.replacement','Frontier.Six.fixed_minimum',
             'Frontier.Six.characterize','Frontier.Six.six',
             'Frontier.Six.need_six','Frontier.Six.inevitable_iff',
             'Frontier.Six.hits_all','Frontier.Six.meeting',
             'Frontier.Six.paid','Frontier.Six.cost',
             'Frontier.Six.common_labels','Frontier.Six.peak_exists',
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
             'Frontier.Cuts.reduction','Frontier.Cuts.core',
             'Erdos278.bag_agrees','Frontier.Sieve.fresh',
             'Frontier.Sieve.repair','Frontier.Sieve.finished',
             'Frontier.Sieve.limited','Frontier.Sieve.level_count',
             'Frontier.Sieve.prime_le','Frontier.Sieve.decay',
             'Frontier.Sieve.height_le','Frontier.Sieve.common',
             'Frontier.Sieve.improves','Frontier.Sieve.contains_core',
             'Frontier.Sieve.upper','Frontier.Bags.sparse',
             'Frontier.Bags.linear_table','Frontier.Bags.ready',
             'Frontier.Bags.entries','Frontier.Bags.maps_letter',
             'Frontier.Bags.complete','Frontier.Bags.attained',
             'Frontier.Bags.greatest','Frontier.Bags.witness',
             'Frontier.Bags.incompatible','Frontier.Bags.joined',
             'Frontier.Bags.locals','Frontier.Bags.Cycle.different',
             'Frontier.Bags.Cycle.same','Frontier.Paths.Coherent.pin',
             'Frontier.Paths.Segment.probe','Frontier.Paths.schedule',
             'Frontier.Paths.test_positive','Frontier.Paths.carry',
             'Frontier.Paths.criterion','Frontier.Paths.distribution',
             'Frontier.Paths.coarsest','Frontier.Paths.Test.counts',
             'Frontier.Paths.Test.swap','Frontier.Paths.projection',
             'Frontier.Paths.order','Frontier.Paths.higher',
             'Frontier.Paths.acts','Frontier.Paths.constrained',
             'Frontier.Paths.lookup_eq','Frontier.Paths.table_eq',
             'Frontier.Paths.volume_eq','Frontier.Paths.admissible_key',
             'Frontier.Paths.admissible_row','Frontier.Paths.Example.strict',
             'Frontier.Paths.Example.direction','Frontier.Cuts.Model.improve',
             'Frontier.Cuts.Model.bounds','Frontier.Cuts.Model.third',
             'Frontier.Cuts.Model.discard','Frontier.Cuts.Model.precision',
             'Frontier.Cuts.Model.up','Frontier.Cuts.Model.down',
             'Frontier.Cuts.Model.answer','Frontier.Cuts.Model.reindex',
             'Frontier.Cuts.maximum','Frontier.Cuts.gcd_shift',
             'Frontier.Cuts.encode','Frontier.Cuts.construct',
             'Frontier.Cuts.length','Frontier.Cuts.realizes']

def tools(root,work,logs,cache):
    work.mkdir()
    details=[]
    for n,(url,rev) in TOOLS.items():
        details.append(pinned(work/n,url,rev,cache/n if cache else None))
    ex,na=work/'lean4export',work/'nanoda_lib'
    check((ex/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.0','exporter base')
    shutil.copyfile(root/'lean-toolchain',ex/'lean-toolchain')
    run(['lake','build','lean4export'],ex,logs/'build-export.log')
    run(['cargo','build','--release','--locked','-j','1'],na,logs/'build-rust.log')
    exporter=ex/'.lake/build/bin/lean4export'
    checker=na/'target/release/nanoda_bin'
    report(logs/'tools.json',dict(versions=details,toolchain=(ex/'lean-toolchain').read_text().strip(),
              rustc=simple(['rustc','--version'],na),cargo=simple(['cargo','--version'],na),
              cargo_lock=sha(na/'Cargo.lock'),exporter=sha(exporter),nanoda=sha(checker)))
    return exporter,checker

def declarations(obj):
    check(len(obj)==1,"unrecognized export declaration")
    k,d=next(iter(obj.items()))
    if k=='inductive':
        for name,kind in [('types','ind'),('ctors','ctor'),('recs','rec')]:
            for entry in d[name]: yield kind,entry
    else:
        check(k in {'def','thm','axiom','quot','opaque'},'unknown exported kind')
        yield k,d

def inspect(source,bad,roots,nodes,logs):
    # Re-encode just the selected theorem record. Every other byte is
    # identical. The proof, name, parameters and earlier type nodes remain.
    names={0:''}
    false=None
    data={}
    changed=[]
    expressions=0
    with source.open('rb') as f, bad.open('xb') as g:
        meta=f.readline()
        header=json.loads(meta)['meta']
        check(header['format']['version']=='3.1.0' and header['lean']['version']=='4.34.1',
              'unsupported export metadata')
        g.write(meta)
        for i,line in enumerate(f,2):
            x=json.loads(line)
            if 'in' in x:
                atom=x.get('str',x.get('num'))
                pre=names[atom['pre']]
                check(x['in'] not in names,'redefined name id')
                names[x['in']]=(pre+'.' if pre else '')+str(atom.get('str',atom.get('i')))
            elif 'ie' in x:
                if 'const' in x and names[x['const']['name']]=='False' and false is None:
                    false=x['ie']
                expressions+=1
            elif 'il' not in x:
                for kind,entry in declarations(x):
                    n=names[entry['name']]
                    check(n not in data, 'duplicate export '+n)
                    check(not entry.get('isUnsafe') and entry.get('safety','safe')=='safe','unsafe export '+n)
                    if kind=='axiom':
                        check(n in ALLOWED,'unexpected postulate '+n)
                    data[n]=kind
                    if n==PRINCIPAL[0]:
                        check(kind=='thm' and false is not None and false!=entry['type'],'control shape')
                        changed.append(dict(name=n,line=i,old=entry['type'],new=false,proof=entry['value']))
                        entry['type']=false
                        line=json.dumps(x,separators=(',',':'),ensure_ascii=False).encode()+b'\n'
            g.write(line)
    check(len(changed)==1,'wrong number of export changes')
    check(all(data.get(n)==row[0] for n,row in roots.items()),'unexported or changed root')
    with (logs/'export.names').open('x') as out:
        for n in sorted(data): out.write(n+'\t'+data[n]+'\n')
    same(data,nodes,'export vs independent graph')
    check(all(data[n]==nodes[n][0] for n in data),'export kind mismatch')
    details=dict(header=header,expressions=expressions,declarations=len(data),
                 roots=len(roots),file_sha256=sha(source),changed=changed[0],mutant_sha256=sha(bad))
    report(logs/'inventory.json',details)
    return details

def configuration(file,display):
    cfg=dict(export_file_path=file.name,use_stdin=False,num_threads=1,stack_size_bytes=268435456,
             permitted_axioms=sorted(ALLOWED),unpermitted_axiom_hard_error=True,
             nat_extension=True,string_extension=True,pp_to_stdout=False,print_success_message=True)
    if display:
        cfg.update(pp_declars=PRINT,pp_output_path='types.txt',pp_options={
            "all":False,"explicit":False,"universes":False,"notation":True,"proofs":False,
            "indent":2,"width":150,"declar_sep":"\n\n"})
    return cfg

def confirm(checker,work,logs,stats):
    report(work/'valid.json',configuration(work/'all.ndjson',True))
    report(work/'wrong.json',configuration(work/'wrong.ndjson',False))
    (work/'types.txt').touch(exist_ok=False)
    extra={'RUST_BACKTRACE':'0'}
    ok=run([checker,'valid.json'],work,logs/'nanoda.log',extra=extra)
    expected=stats['declarations']
    check(expected>0 and ok.strip()==f"Checked {expected} declarations with no errors",'Nanoda count or report')
    types=(work/'types.txt').read_text()
    for n in PRINT:
        check(re.search('theorem '+re.escape(n)+r'(?=\s|\.\{)',types),'missing printed theorem '+n)
    shutil.copyfile(work/'types.txt',logs/'nanoda-types.txt')
    altered=run([checker,'wrong.json'],work,logs/'mutated.log',extra=extra,fail=True)
    check('assertion failed: self.def_eq(u, v)' in altered and 'src/tc.rs' in altered and
          'with no errors' not in altered,'wrong cause of rejection by Nanoda')

def verify(root,work,logs,cache,old,roots,nodes):
    exporter,checker=tools(root,work,logs,cache)
    src=work/'all.ndjson'
    bad=work/'wrong.ndjson'
    modules=['Frontier','Interface']+(['Legacy'] if old else [])
    args=['lake','env',exporter,*modules,'--',*roots]
    run(args,root,src,capture=False,stderr=logs/'export.stderr')
    check(src.stat().st_size>0 and not (logs/'export.stderr').read_text().strip(),'export diagnostics')
    stats=inspect(src,bad,roots,nodes,logs)
    confirm(checker,work,logs,stats)
    return stats
