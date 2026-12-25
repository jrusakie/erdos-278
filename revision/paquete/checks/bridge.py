"""Generate an isolated consumer, with an optional second check against
the official compiled FC module. No mathematical file imports either
consumer. This is specific to the SHA-256 pinned below."""
from pathlib import Path
import hashlib

BASE = Path(__file__).resolve().parents[1]
FC = "5f2098d5aa4410777edbbc2d49b5b8671eec7835"
DIGEST = "17998028c5089c207c23c12c17e0aedd306202a2469459c51377e7597c01ab24"
CORE = "Arithmetic Semantics Prune Tree Correct Observe Coordinates Align Statement Maximum Minimum".split()

def spec():
    data = (BASE / "spec/278.lean.txt").read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("wrong FC source")
    return data.decode()

def replace_once(s, a, b):
    if s.count(a) != 1:
        raise ValueError(f"expected a unique match for {a}")
    return s.replace(a,b)

def generate(external=False):
    s = spec()
    defs = s.split("namespace CongruenceCovering\n",1)[1].split("end CongruenceCovering",1)[0]
    var = s.split("variable ",1)[1].split("\n",1)[0]
    if var != "{ι : Type*} [Fintype ι]" or s.count("variable " + var) != 2:
        raise ValueError("unexpected source parameters")
    ans = s.split("def erdos_278.parts.i.answer ",1)[1].split(" := sorry",1)[0]
    def quantified(block):
        args, result = block.split(" :\n",1)
        return "∀ " + args + ",\n" + result
    def body(name):
        return quantified(s.split("theorem " + name + " ",1)[1].split(" := by\n  sorry",1)[0])
    mx = replace_once(body("erdos_278.parts.i"), "erdos_278.parts.i.answer", "f")
    mn = body("erdos_278_min")
    ty = quantified(ans + "\n") if " :\n" in ans else quantified(replace_once(ans,") : ",") :\n"))
    src = s.split("module\n",1)[0] + '-- Adapted. Extracted propositions, no reference proofs.\nimport Frontier.Minimum\n'
    if external:
        src += 'import FormalConjectures.ErdosProblems.«278»\n'
    src += "\nnamespace FCQuestion\n" + defs + "\nuniverse u\n"
    src += "def AnswerType : Type := " + ty + "\n"
    src += "def Maximum (f : AnswerType) : Prop := " + mx + "\n"
    src += "def Minimum : Prop := ∀ " + var.replace("Type*","Type u") + ",\n  " + mn + "\n"
    if "sorry" in src or "admit" in src:
        raise ValueError("untrusted proof fragment")
    def link(tag, cc, ee):
        return f"""
theorem {tag}_covered : @Covered.{{u}} = @{cc}.Covered.{{u}} := rfl
theorem {tag}_density : @HasNatDensity = @{cc}.HasNatDensity := rfl
theorem {tag}_answer : AnswerType = type_of% @{ee}.erdos_278.parts.i.answer := rfl
theorem {tag}_maximum : Maximum {ee}.erdos_278.parts.i.answer =
    type_of% @{ee}.erdos_278.parts.i := rfl
theorem {tag}_minimum : Minimum.{{u}} = type_of% @{ee}.erdos_278_min.{{u}} := rfl
"""
    cc, ee = ("AnsweredCovering","Answer278") if external else ("CongruenceCovering","Erdos278")
    src += link("candidate", cc, ee)
    # Check that the designated answer and witness unfold to this
    # specific evaluation of the tabular algorithm on the subtype.
    src += f"""
theorem formula (A : Finset ℕ) :
    {ee}.erdos_278.parts.i.answer A =
      let n := fun i : ↥A => i.val
      let L := (Finset.univ : Finset ↥A).lcm n
      let t := Frontier.Plan.ofList ((Finset.univ : Finset ↥A).sort (· ≥ ·))
      ((L - Frontier.holes n t : ℕ) : ℝ) / L := rfl

theorem labels (A : Finset ℕ) :
    {ee}.residues A =
      let t := Frontier.Plan.ofList ((Finset.univ : Finset ↥A).sort (· ≥ ·))
      fun i : ↥A => (Frontier.witness (fun j : ↥A => j.val) t i : ℤ) := rfl
"""
    if external:
        src += link("upstream", "CongruenceCovering", "Erdos278")
    else:
        src = src.replace('import Frontier.Minimum', 'import Frontier.Bags.Combine\nimport Frontier.Bags.Odd\nimport Frontier.Cuts.Core\nimport Frontier.Paths.Walk\nimport Frontier.Conflict.Restore\nimport Frontier.Conflict.Example\nimport Frontier.Conflict.Trim\nimport Frontier.Six.Family\nimport Frontier.Peel.Answer\nimport Frontier.Range.Optimal\nimport Frontier.Frequency.Density\nimport Frontier.Scale.Separation\nimport Frontier.Backtrack.Density\nimport Frontier.Compact.Answer\nimport Frontier.Minimum')
        src += """
theorem bag_maximum : Maximum Erdos278.bag_value = type_of% @Erdos278.bag_maximum := rfl

theorem bag_plan (A : Finset ℕ) :
    Erdos278.bag_plan A =
      let n := fun i : ↥A => i.val
      let l := (Finset.univ : Finset ↥A).sort (· ≤ ·)
      Frontier.Bags.build (Frontier.Sieve.net n) (Frontier.Sieve.net n) l := rfl

theorem bag_value (A : Finset ℕ) :
    Erdos278.bag_value A =
      let n := fun i : ↥A => i.val
      let T := Erdos278.bag_plan A
      let w := Frontier.Bags.width T
      let h := Frontier.Sieve.depthBound (Fintype.card ↥A) w
      let score := (Frontier.Bags.chosen n (2*w) h T).2
      (score.toNat : ℝ) / (Finset.univ.lcm n : ℕ) := rfl

theorem bag_residues (A : Finset ℕ) :
    Erdos278.bag_residues A =
      let n := fun i : ↥A => i.val
      let T := Erdos278.bag_plan A
      let w := Frontier.Bags.width T
      let h := Frontier.Sieve.depthBound (Fintype.card ↥A) w
      let a := Frontier.Bags.labels n (2*w) h T
      fun i : ↥A => (((Frontier.Sieve.result n).2 a i % i.val : ℕ) : ℤ) := rfl

theorem bag_bound : (∀ A : Finset ℕ,
    let T := Erdos278.bag_plan A
    Frontier.Bags.nodes T = 2*A.card+1 ∧
    Frontier.Bags.work (fun i : ↥A => i.val) T ≤
      (2*A.card+1) * (Frontier.Bags.factor (Frontier.Bags.width T) * (A.card+1))) =
    type_of% @Erdos278.bag_bound := rfl

theorem bag_width (r w : ℕ) :
    Frontier.Sieve.depthBound r w = 4*w*(Nat.log 2 r + 1)^2 := rfl

theorem bag_places (m r h : ℕ) :
    Frontier.Bags.places m r h = ((h+1) * (r+1)^m)^(m*m*r.primesLE.card) := rfl

theorem bag_safe (n : ι → ℕ) (E : Finset (ι × ι)) (i : ι) (d : ℕ) :
    Frontier.Sieve.safe n E i d =
      (∀ j ∈ Frontier.Sieve.loose n E i d,
       (Frontier.Sieve.loose n E i d).card <
         (n i).gcd (n j) / ((n i).gcd (n j)).gcd d) := rfl

theorem bag_net (n : ι → ℕ) :
    Frontier.Sieve.net n =
      let G := (Finset.univ : Finset ι).offDiag
      let M := Frontier.Sieve.moves ι (Fintype.card ι) (Nat.log 2 (Frontier.period n) + 1)
      (Frontier.Sieve.run n M G.card G).1 := rfl

omit [Fintype ι] in
theorem bag_match (d : ℕ) (S : Finset ι) (a b : ι → ℕ) :
    Frontier.Bags.matchOn d S a b = (∀ i ∈ S, ∀ j ∈ S,
      d.gcd (a i - a j + (a j - a i)) = d.gcd (b i - b j + (b j - b i))) := rfl

theorem bag_lift : (∀ {I : Type u} [_inst : Fintype I] {n : I → ℕ},
    (∀ i, 0 < n i) → ∀ a : I → ℕ,
    Frontier.Conflict.outcome n Finset.univ.offDiag (Frontier.Sieve.lift n a) =
      Frontier.Conflict.outcome n (Frontier.Sieve.net n) a) =
    type_of% @Frontier.Sieve.exact_lift.{u} := rfl

open scoped Classical in
theorem path_key (n : ι → ℕ) (E : Finset (ι × ι)) (S : Finset ι) (a : ι → ℕ) (i j : ι) :
    Frontier.Paths.key n E S a i j =
      ((Frontier.Paths.tests n E S i j).filter (fun d => a i ≡ a j [MOD d])).lcm id := rfl

open scoped Classical in
theorem path_test (n : ι → ℕ) (E : Finset (ι × ι)) (S : Finset ι) (a b : ι → ℕ) :
    Frontier.Paths.Test n E S a b =
    (∀ i ∈ S, ∀ j ∈ S, ∀ T ⊆ Sᶜ, ∀ d, Frontier.Paths.Segment n E i j T d →
      (a i ≡ a j [MOD d] ↔ b i ≡ b j [MOD d])) := rfl

open scoped Classical in
theorem path_response (n : ι → ℕ) (E : Finset (ι × ι)) (S : Finset ι) (a : ι → ℕ) :
    Frontier.Paths.responses n E S a =
    {H | ∃ x : ι → ℕ, (∀ i ∈ S, x i = a i) ∧ E ∩ Frontier.Peel.graph n x = H} := rfl

theorem path_exact : (∀ {I : Type u} {n a b : I → ℕ}
    {S : Finset I} {E : Frontier.Peel.Edges I} [_inst : Fintype I], (∀ i, 0 < n i) →
    (Frontier.Paths.key n E S a = Frontier.Paths.key n E S b ↔
      Frontier.Paths.responses n E S a = Frontier.Paths.responses n E S b) ∧
    (Frontier.Paths.key n E S a = Frontier.Paths.key n E S b ↔
      Frontier.Paths.multiplicity n E S a = Frontier.Paths.multiplicity n E S b)) =
    type_of% @Frontier.Paths.exact.{u} := rfl

theorem cut_score {r : ℕ} (n : Fin r → ℕ) (N : ℕ) (ρ : ℝ) :
    Frontier.Cuts.score n N ρ = (N:ℝ)^2 * ((∑ i, 1/(n i:ℝ)) - ρ) := rfl

theorem cut_size {r : ℕ} (F : Fin r → Fin r → Prop) (n : Fin r → ℕ) (N : ℕ) (ρ : ℝ) :
    Frontier.Cuts.size F n N ρ =
      (Frontier.Cuts.edges F).card - ⌈Frontier.Cuts.score n N ρ⌉₊ := rfl

open scoped Classical in
theorem cut_edges {r : ℕ} (F : Fin r → Fin r → Prop) (s : Finset (Fin r)) :
    Frontier.Cuts.across F s =
      ((Frontier.Cuts.edges F).filter fun e => ¬(e.1 ∈ s ↔ e.2 ∈ s)).card := rfl

theorem cut_length (r : ℕ) :
    Frontier.Cuts.lengthBound r =
      let u := max 8 (Nat.log 2 (r*r+2*r) + 1)
      let d := (r*r+1) * (2*u) + 1
      r * (u+d+3+d*(r*r)+2) := rfl

omit [Fintype ι] in
theorem prefix_rest (n : ι → ℕ) (d : ℕ) (i : ι) :
    Frontier.rest n d i = n i / (n i).gcd d := rfl

open scoped Classical in
theorem prefix_key (n : ι → ℕ) (d : ℕ) (x : ι → ℕ) :
    Frontier.Conflict.key n d x =
    (Frontier.Conflict.front (fun i => n i / (n i).gcd d)
      (Frontier.Conflict.state n d x)).biUnion id := rfl

theorem prefix_labels (n : ι → ℕ) (d : ℕ) (x a : ι → ℕ) :
    Frontier.Conflict.restore n d x a =
      let z := (Frontier.Conflict.scan n d x a).headD (fun _ => 0)
      fun i => Frontier.Conflict.build n d x z i % n i := rfl

omit [Fintype ι] in
theorem prefix_fits (n : ι → ℕ) (d : ℕ) (x a : ι → ℕ) :
    Frontier.Conflict.Fits n d x a = (∀ i, a i ≡ x i [MOD (n i).gcd d]) := rfl

omit [Fintype ι] in
theorem prefix_score (n : ι → ℕ) (d : ℕ) (x y : ι → ℕ) :
    Frontier.Conflict.Scores n d x y =
      (∀ F : Finset (Finset ι), ∀ w : Finset ι → ℝ, (∀ s ∈ F, 0 ≤ w s) →
        ∀ a, Frontier.Conflict.Fits n d y a → ∃ b, Frontier.Conflict.Fits n d x b ∧
        Frontier.Peel.joint n a F w ≤ Frontier.Peel.joint n b F w) := rfl

omit [Fintype ι] in
theorem fixed_prefix (n : ι → ℕ) (C : List (ι → ℕ)) :
    Frontier.Six.Fixed n C =
      (∀ y, ∃ x ∈ C, Frontier.Conflict.Scores n 2 x y) := rfl

omit [Fintype ι] in
theorem adaptive_prefix (n : ι → ℕ) (C : List (ι → ℕ)) :
    Frontier.Six.Adaptive n C =
      (∀ F : Finset (Finset ι), ∀ w : Finset ι → ℝ, (∀ s ∈ F, 0 ≤ w s) →
        ∃ x ∈ C, ∃ b, Frontier.Conflict.Fits n 2 x b ∧
          ∀ a, Frontier.Peel.joint n a F w ≤ Frontier.Peel.joint n b F w) := rfl

theorem prefix_counts : (∀ {I : Type u} [_inst : Fintype I] {m : ℕ} {n : I → ℕ},
    Frontier.Six.Shape m n → 7 ≤ m →
    (∃ C, Frontier.Six.Fixed n C ∧ C.length = (2*m+1).choose (m+1)) ∧
    (∀ C, Frontier.Six.Fixed n C → (2*m+1).choose (m+1) ≤ C.length) ∧
    2^m ≤ (2*m+1).choose (m+1) ∧
    (∃ C, Frontier.Six.Adaptive n C ∧ C.length = 6) ∧
    (∀ C, Frontier.Six.Pairs n C → 6 ≤ C.length)) =
    type_of% @Frontier.Six.quantifiers.{u} := rfl

omit [Fintype ι] in
theorem price_test (n : ι → ℕ) (D : ℕ) :
    Frontier.Six.inevitable n D =
      (∀ a : ι → ℕ, ∃ i j, i ≠ j ∧ a i ≡ a j [MOD (n i).gcd (n j)] ∧ (n i).lcm (n j) ≤ D) := rfl

theorem price_value (n : ι → ℕ) (D : ℕ) :
    Frontier.Six.cap n D = (∑ i, 1 / (n i : ℝ)) - 1 / (D : ℝ) := rfl

theorem column_maximum : Maximum Erdos278.column_value = type_of% @Erdos278.column_maximum := rfl

theorem column_formula (A : Finset ℕ) :
    Erdos278.column_value A =
      let n := fun i : ↥A => i.val
      let L := (Finset.univ : Finset ↥A).lcm n
      let pick := Frontier.Peel.first n (Frontier.Peel.trials n)
      ((Frontier.Compact.volume n Finset.univ pick).toNat : ℝ) / L := rfl

theorem column_labels (A : Finset ℕ) :
    Erdos278.column_residues A =
      let n := fun i : ↥A => i.val
      let pick := Frontier.Peel.first n (Frontier.Peel.trials n)
      fun i : ↥A => ((pick i % i.val : ℕ) : ℤ) := rfl

theorem column_tree (A : Finset ℕ) :
    Frontier.Peel.trials (fun i : ↥A => i.val) =
      let n := fun i : ↥A => i.val
      let r := Fintype.card ↥A
      let T := 4 ^ (Nat.log 2 (r * (Nat.log 2 r + 1)) / 4)
      let l := Frontier.Peel.schedule T r (Nat.log 2 (Frontier.period n) + 1)
      Frontier.Peel.tree l (Finset.univ : Finset ↥A).offDiag n
        (Frontier.Peel.weight l * Frontier.period n) := rfl

theorem column_bound : (∀ (A : Finset ℕ),
    let r := A.card
    let B := 48 * r * 4 ^ (Nat.log 2 (r * (Nat.log 2 r + 1)) / 4)
    B^2 ≤ 2304*(r^3*(Nat.log 2 r+1)) ∧
      (Frontier.Peel.trials (fun i : ↥A => i.val)).length ≤ 2^B) =
    type_of% @Erdos278.column_bound := rfl

omit [Fintype ι] in
theorem pair_tests (n : ι → ℕ) (C : List (ι → ℕ)) :
    Frontier.Peel.Pairwise n C = (∀ F : Finset (Finset ι), (∀ s ∈ F, s.card = 2) →
      ∃ b ∈ C, ∀ a : ι → ℕ, (∑ s ∈ F, Frontier.Peel.fraction n a s) ≤
        ∑ s ∈ F, Frontier.Peel.fraction n b s) := rfl

theorem range_ratio : (∀ {I : Type u} [_inst : Fintype I] {r : ℕ} {n : I → ℕ},
    Frontier.Range.Saturated r n → ∀ t : ℕ, (34*t+2)^4 ≤ r →
      (2^Frontier.Scale.bits n)^t ≤ (Frontier.Abundant.densities n).card^(2*t+1)) =
    type_of% @Frontier.Range.Saturated.ratio.{u} := rfl

theorem range_gap : (∀ {I : Type u} [_inst : Fintype I] {r : ℕ} {n : I → ℕ},
    Frontier.Range.Saturated r n →
    2^Frontier.Scale.bits n ≤ (Frontier.Abundant.densities n).card^2 * 2^(9*r*Nat.log 2 r)) =
    type_of% @Frontier.Range.Saturated.values.{u} := rfl

theorem range_square : (∀ {I : Type u} [_inst : Fintype I] {r : ℕ} {n : I → ℕ},
    Frontier.Range.Saturated r n → (Frontier.Range.densities n).card^2 ≤ ∏ i, n i) =
    type_of% @Frontier.Range.Saturated.ceiling.{u} := rfl

theorem frequency_maximum : Maximum Erdos278.frequency_answer =
    type_of% @Erdos278.frequency_maximum := rfl

theorem frequency_formula (A : Finset ℕ) :
    Erdos278.frequency_answer A =
      let n := fun i : ↥A => i.val
      let L := (Finset.univ : Finset ↥A).lcm n
      let t := Frontier.Plan.ofList ((Finset.univ : Finset ↥A).sort (· ≥ ·))
      ((L - Frontier.Frequency.cost n t : ℕ) : ℝ) / L := rfl

theorem frequency_labels (A : Finset ℕ) :
    Erdos278.frequency_residues A =
      let n := fun i : ↥A => i.val
      let t := Frontier.Plan.ofList ((Finset.univ : Finset ↥A).sort (· ≥ ·))
      fun i : ↥A => ((Frontier.Frequency.build n t 1 (Frontier.Frequency.root n t) i % i.val : ℕ) : ℤ) := rfl

theorem closed_formula (n : ι → ℕ) :
    Frontier.Abundant.answer n =
      let s := (Finset.univ : Finset ι)
      let L := s.lcm n
      let H := Frontier.Abundant.longRows n s
      let d := Frontier.Abundant.shared n s
      let D := Frontier.Abundant.columns n s
      let F := Frontier.Anchor.faces n s H d (Frontier.Abundant.residues n)
      let r := Frontier.rest n d
      let P := H.prod r
      let U := H.prod (fun i => r i - 1)
      let T := (D.prod (fun q => (Finset.range q).sum (F q))) * P -
        D.prod (fun q => F q 0) * (P - U)
      ((L - T : ℕ) : ℝ) / L := rfl

theorem many_values : (∀ {I : Type} [_inst : Fintype I] {r : ℕ} {n : I → ℕ},
    Frontier.Scale.Example r n →
    2 ^ Frontier.Scale.bits n ≤ (Frontier.Abundant.densities n).card ^ (80 : ℕ)) =
    type_of% @Frontier.Scale.Example.values := rfl

theorem ray_maximum : Maximum Erdos278.ray_answer = type_of% @Erdos278.ray_maximum := rfl

theorem ray_formula (A : Finset ℕ) :
    Erdos278.ray_answer A =
      let n := fun i : ↥A => i.val
      let L := (Finset.univ : Finset ↥A).lcm n
      let t := Frontier.Plan.ofList ((Finset.univ : Finset ↥A).sort (· ≥ ·))
      ((L - Frontier.Backtrack.cost n t : ℕ) : ℝ) / L := rfl

theorem ray_labels (A : Finset ℕ) :
    Erdos278.ray_residues A =
      let n := fun i : ↥A => i.val
      let t := Frontier.Plan.ofList ((Finset.univ : Finset ↥A).sort (· ≥ ·))
      fun i : ↥A => ((Frontier.Backtrack.build n t 1 (Frontier.Backtrack.entry n t) i % i.val : ℕ) : ℤ) := rfl

theorem compact_maximum : Maximum (fun A =>
    (Erdos278.covered_in_period A : ℝ) / Frontier.period (fun i : ↥A => i.val)) =
    type_of% @Erdos278.sparse_maximum := rfl

theorem compact_labels (A : Finset ℕ) :
    Erdos278.short_residues A =
      let n := fun i : ↥A => i.val
      let F := (Finset.univ : Finset ↥A)
      let l := Frontier.Compact.generate (Frontier.Compact.cap n F) (F.sort (· ≤ ·))
        (2^(Frontier.Compact.pairs n F).card)
      (l.filter (Frontier.Compact.small n)).foldl
        (Frontier.Compact.select (Frontier.Compact.volume n F)) (fun _ => 0) := rfl

theorem compact_formula (A : Finset ℕ) :
    Erdos278.covered_in_period A =
      (Frontier.Compact.volume (fun i : ↥A => i.val) Finset.univ (Erdos278.short_residues A)).toNat := rfl
"""
    src += "\nend FCQuestion\n"
    return src

def make_core(root, source):
    dest = root / "Frontier"
    dest.mkdir(exist_ok=True)
    for name in CORE:
        f = name+".lean"
        data = (source / "Frontier" / f).read_text()
        data = data.replace("CongruenceCovering","AnsweredCovering").replace("Erdos278","Answer278")
        (dest / f).write_text(data)

def controls():
    text = generate()
    yield "DifferentSet", replace_once(text,"{x : ℕ | Covered (fun n : ↥A", "{x : ℕ | ¬Covered (fun n : ↥A")
    yield "DifferentLimit", replace_once(text,"Finset.range N","Finset.range (2*N)")
    yield "DifferentMinimum", replace_once(text,"δ 0 ≤ δ a","δ a ≤ δ 0")
    yield "DifferentAnswer", replace_once(text,"L - Frontier.holes n t","L - 0")
    yield "DifferentRay", replace_once(text,"L - Frontier.Backtrack.cost n t","L - 0")
    yield "DifferentBuild", replace_once(text,"Frontier.Backtrack.build n t 1","Frontier.Backtrack.build n t 2")
    yield "DifferentFrequency", replace_once(text,"L - Frontier.Frequency.cost n t","L - 0")
    yield "DifferentRequest", replace_once(text,"Frontier.Frequency.build n t 1","Frontier.Frequency.build n t 2")
    yield "DifferentCorrection", replace_once(text,"F q 0) * (P - U)","F q 1) * (P - U)")
    yield "DifferentPower", replace_once(text,"^ (80 : ℕ)","^ (79 : ℕ)")
    yield "DifferentBudget", replace_once(text,"(2^(Frontier.Compact.pairs n F).card)","0")
    yield "DifferentColumn", replace_once(text,"n Finset.univ pick).toNat","n Finset.univ (fun _ => 0)).toNat")
    yield "DifferentResidue", replace_once(text,"pick i % i.val","pick i % (i.val+1)")
    yield "DifferentTree", replace_once(text,"(Finset.univ : Finset ↥A).offDiag n","∅ n")
    yield "DifferentExponent", replace_once(text,"2304*(r^3*","2304*(r^2*")
    yield "DifferentTests", replace_once(text,"s.card = 2","s.card = 3")
    yield "DifferentRatio", replace_once(text,".card^(2*t+1)",".card^(2*t+2)")
    yield "DifferentError", replace_once(text,"2^(9*r*Nat.log","2^(8*r*Nat.log")
    yield "DifferentUpper", replace_once(text,"densities n).card^2 ≤ ∏","densities n).card^3 ≤ ∏")
    yield "DifferentKey", replace_once(text,"(Frontier.Conflict.front (fun i => n i / (n i).gcd d)\n      (Frontier.Conflict.state n d x)).biUnion id","∅")
    yield "DifferentResidual", replace_once(text,"Frontier.rest n d i = n i / (n i).gcd d","Frontier.rest n d i = n i / d")
    yield "DifferentRestore", replace_once(text,"build n d x z i % n i","build n d x a i % n i")
    yield "DifferentFit", replace_once(text,"x i [MOD (n i).gcd d]","x i [MOD n i]")
    yield "DifferentExtends", replace_once(text,"Fits n d y a →","Fits n d x a →")
    yield "DifferentFixed", replace_once(text,"Scores n 2 x y","Scores n 2 y x")
    yield "DifferentAdaptive", replace_once(text,"Fits n 2 x b ∧","Fits n 2 x b ∨")
    yield "DifferentSix", replace_once(text,"Pairs n C → 6","Pairs n C → 5")
    yield "DifferentThreshold", replace_once(text,"(n i).lcm (n j) ≤ D","(n i).lcm (n j) < D")
    yield "DifferentPrice", replace_once(text,"- 1 / (D : ℝ)","- 2 / (D : ℝ)")
    yield "DifferentBagValue", replace_once(text,"(score.toNat : ℝ) / (Finset.univ.lcm n : ℕ)","(0 : ℝ)")
    yield "DifferentBagResidues", replace_once(text,"result n).2 a i % i.val","result n).2 a i % (i.val+1)")
    yield "DifferentBagCount", replace_once(text,"nodes T = 2*A.card+1","nodes T = 2*A.card")
    yield "DifferentDepth", replace_once(text,"4*w*(Nat.log 2 r + 1)^2","4*w*(Nat.log 2 r + 1)")
    yield "DifferentPlaces", replace_once(text,"m*m*r.primesLE.card","m*r.primesLE.card")
    yield "DifferentStrict", replace_once(text,"loose n E i d).card <","loose n E i d).card ≤")
    yield "DifferentSieve", replace_once(text,"run n M G.card G","run n M 0 G")
    yield "DifferentMatch", replace_once(text,"d.gcd (b i - b j + (b j - b i))","d.gcd (b i - b j)")
    yield "DifferentLift", replace_once(text,"outcome n (Frontier.Sieve.net n) a","outcome n Finset.univ.offDiag a")
    yield "DifferentPathKey", replace_once(text,"[MOD d])).lcm id","[MOD d])).gcd id")
    yield "DifferentInterior", replace_once(text,"∀ T ⊆ Sᶜ,","∀ T ⊆ S,")
    yield "DifferentPins", replace_once(text,"(∀ i ∈ S, x i = a i)","(∀ i, x i = a i)")
    yield "DifferentMasks", replace_once(text,"E ∩ Frontier.Peel.graph n x","E ∪ Frontier.Peel.graph n x")
    yield "DifferentCounts", replace_once(text,"multiplicity n E S b))","multiplicity n E S a))")
    yield "DifferentScale", replace_once(text,"(N:ℝ)^2 *","(N:ℝ)^3 *")
    yield "DifferentRounding", replace_once(text,"⌈Frontier.Cuts.score n N ρ⌉₊","⌊Frontier.Cuts.score n N ρ⌋₊")
    yield "DifferentParity", replace_once(text,"¬(e.1 ∈ s ↔ e.2 ∈ s)","(e.1 ∈ s ↔ e.2 ∈ s)")
    yield "DifferentCutBits", replace_once(text,"r * (u+d+3+d*(r*r)+2)","r * (u+d+3+d*r+2)")
