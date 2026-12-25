import Frontier.Coordinates
import Frontier.Observe

/-! Free exterior rows. Price tests use shared low residues as labels.
Repeating a test gives it an integer weight. No nesting of the labels in
the tests is required. Recolouring choices, however, are simultaneous. -/

namespace Frontier
open Finset
open scoped Classical
noncomputable section

abbrev Atom := ℕ × ℕ
abbrev Test := Finset Atom
abbrev Ink := Atom → ℕ

def Legal (d : ℕ) (T : Test) := ∀ j ∈ T, j.1 ∣ d ∧ j.2 < j.1

def Miss (T : Test) (φ : Ink) (y : ℕ) := ∀ j ∈ T, ¬ y ≡ φ j [MOD j.1]

def response (d : ℕ) (v : Vector) (φ : Ink) (T : Test) :=
  ∑ y ∈ range d, if Miss T φ y then v y else 0

def invoice (d : ℕ) (v : Vector) (φ : Ink) (m : ℕ) (T : ℕ → Test) :=
  ∑ z ∈ range m, response d v φ (T z)

def PriceLe (d : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ (m : ℕ) (T : ℕ → Test), (∀ z < m, Legal d (T z)) →
    ∃ u ∈ U, ∃ φ : Ink, invoice d u φ m T ≤ invoice d v Prod.snd m T

/-- All auxiliary periods are allowed to be enlarged by divisors of P.
We use Q = lcm(d, actual exterior period) for a cut of a given tree. -/
def TailLe (P d : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ (I : Type) (n : I → ℕ) (s : Finset I) (q : ℕ), 0 < q → P.gcd q = d →
    (∀ i ∈ s, n i ∣ q) → ∀ b : I → ℕ,
    ∃ u ∈ U, ∃ b' : I → ℕ,
      observe n s q (fun x => u (x % d)) b' ≤ observe n s q (fun x => v (x % d)) b

variable {I : Type*}

def tag (n : I → ℕ) (d : ℕ) (b : I → ℕ) (i : I) : Atom :=
  ((n i).gcd d, b i % (n i).gcd d)

def active (n : I → ℕ) (s : Finset I) (d : ℕ) (b c : I → ℕ) (z : ℕ) : Test :=
  (s.filter fun i => z ≡ c i [MOD n i / (n i).gcd d]).image (tag n d b)

def repaint (n : I → ℕ) (q d : ℕ) (b c : I → ℕ) (φ : Ink) (i : I) :=
  pack q d (φ (tag n d b i)) (c i)

theorem legal_active (n : I → ℕ) (s : Finset I) {d : ℕ} (hd : 0 < d) (b c : I → ℕ)
    (z : ℕ) : Legal d (active n s d b c z) := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact ⟨Nat.gcd_dvd_right _ _, Nat.mod_lt _ (Nat.gcd_pos_of_pos_right _ hd)⟩

theorem active_iff {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    {n : I → ℕ} {s : Finset I} (hn : ∀ i ∈ s, n i ∣ q)
    (b c : I → ℕ) (φ : Ink) (y z : ℕ) :
    avoids n s (repaint n q d b c φ) (pack q d y z) ↔ Miss (active n s d b c z) φ y := by
  unfold avoids Miss active
  simp only [forall_mem_image, mem_filter]
  constructor
  · intro h i hi hy
    exact h i hi.1 ((pack_iff hq hd (hn i hi.1) _ _ _ _).mpr ⟨hy,hi.2⟩)
  · intro h i hi he
    obtain ⟨hl,hr⟩ := (pack_iff hq hd (hn i hi) y (φ (tag n d b i)) z (c i)).mp he
    exact @h i ⟨hi,hr⟩ hl

theorem price_identity {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    {n : I → ℕ} {s : Finset I} (hn : ∀ i ∈ s, n i ∣ q)
    (b c : I → ℕ) (φ : Ink) (v : Vector) :
    observe n s q (fun x => v (x % d)) (repaint n q d b c φ) =
    invoice d v φ (q / d) (active n s d b c) := by
  rw [observe, pack_sum hq hd]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y hy
  rw [show pack q d y z % d = y from Eq.trans (pack_left hq hd y z) (Nat.mod_eq_of_lt (mem_range.mp hy))]
  exact if_congr (active_iff hq hd hn b c φ y z) rfl rfl

theorem base_price {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    {n : I → ℕ} {s : Finset I} (hn : ∀ i ∈ s, n i ∣ q)
    (b c : I → ℕ) (hc : ∀ i, pack q d (b i % d) (c i) = b i % q) (v : Vector) :
    observe n s q (fun x => v (x % d)) b =
    invoice d v Prod.snd (q / d) (active n s d b c) := by
  rw [← price_identity hq hd hn b c]
  apply sum_congr rfl
  intro x _
  apply if_congr _ rfl rfl
  unfold avoids
  refine forall_congr' (fun i => forall_congr' fun hi => ?_)
  have hg : b i % d ≡ (tag n d b i).2 [MOD (n i).gcd d] :=
    ((Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_right _ _)).trans (Nat.mod_modEq _ _).symm
  have he := (pack_iff hq hd (hn i hi) _ _ (c i) (c i)).mpr ⟨hg,Nat.ModEq.rfl⟩
  rw [hc] at he
  have hh : b i % n i = repaint n q d b c Prod.snd i % n i :=
    (((Nat.mod_modEq _ _).of_dvd (hn i hi)).symm.trans he)
  rw [hh]

theorem PriceLe.reoptimize {d q : ℕ} {v : Vector} {U : Set Vector} (h : PriceLe d U v)
    (hq : 0 < q) (hd : d ∣ q)
    {n : I → ℕ} {s : Finset I} (hn : ∀ i ∈ s, n i ∣ q) (b : I → ℕ) :
    ∃ u ∈ U, ∃ b' : I → ℕ,
      observe n s q (fun x => u (x % d)) b' ≤ observe n s q (fun x => v (x % d)) b := by
  choose c _ hc using fun i => pack_repr hq hd (b i)
  obtain ⟨u,hu,φ,hφ⟩ := h (q/d) (active n s d b c)
    (fun z _ => legal_active n s (Nat.pos_of_dvd_of_pos hd hq) b c z)
  refine ⟨u,hu,repaint n q d b c φ,?_⟩
  rw [base_price hq hd hn b c hc, price_identity hq hd hn]
  exact hφ

theorem PriceLe.tail {P d : ℕ} {U : Set Vector} {v : Vector} (h : PriceLe d U v) :
    TailLe P d U v := by
  intro I n s q hq hg hn b
  exact h.reoptimize hq (hg ▸ Nat.gcd_dvd_right P q) hn b

theorem substitute {n : I → ℕ} [DecidableEq I] (hn : ∀ i, 0 < n i) {s t : Finset I}
    (hst : Disjoint s t) (a b : I → ℕ) (U : Set (I → ℕ))
    (h : let d := (spanOf n s).gcd (spanOf n t)
         PriceLe d (profile n s d '' U) (profile n s d a)) :
    ∃ a' ∈ U, ∃ b', profile n (s ∪ t) 1 (stitch s a' b') 0 ≤
      profile n (s ∪ t) 1 (stitch s a b) 0 := by
  obtain ⟨_,⟨a',ha',rfl⟩,b',hb⟩ := h.reoptimize (span_pos hn t)
    (Nat.gcd_dvd_right _ _) (fun _ hi => dvd_lcm hi) b
  exact ⟨a',ha',b',by simpa only [observe_glue hn hst] using hb⟩

end
end Frontier
