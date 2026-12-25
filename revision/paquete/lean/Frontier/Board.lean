import Frontier.BoxCRT
import Frontier.Probe

/-! Any rectangular product of finite alphabets is available to an
exterior made of indexed arithmetic progressions. Trimming rows have
free residues too. They leave at least the requested alphabet sizes. -/
namespace Frontier.Grid
open Finset
open scoped Classical
noncomputable section

structure Board (C R : Type) where
  rows : Finset R
  shared : R → ℕ
  cols : R → Finset C

structure Marks (C R : Type) where
  ink : R → ℕ
  tile : R → C → ℕ

namespace Board
variable {C R : Type} (B : Board C R)

def Fits (d : ℕ) := ∀ i ∈ B.rows, B.shared i ∣ d

def Safe (a : Marks C R) (y : ℕ) (z : C → ℕ) :=
  ∀ r ∈ B.rows, y ≡ a.ink r [MOD B.shared r] → ¬ ∀ i ∈ B.cols r, z i = a.tile r i

def moduli (p : C → ℕ) : R ⊕ (C × ℕ) → ℕ :=
  Sum.elim (fun i => B.shared i * ∏ j ∈ B.cols i, p j) (fun u => p u.1)

def read (d : ℕ) (p : C → ℕ) (b : R ⊕ (C × ℕ) → ℕ) : Marks C R :=
  ⟨fun r => b (.inl r) % d, fun r i => b (.inl r) % p i⟩

variable [DecidableEq C] [Fintype C]

def kept (D : C → Finset ℕ) (a : Marks C R) (y : ℕ) :=
  (Fintype.piFinset D).filter (B.Safe a y)

def cost (d : ℕ) (v : Vector) (D : C → Finset ℕ) (a : Marks C R) :=
  ∑ y ∈ range d, v y * (B.kept D a y).card

def surplus (p h : C → ℕ) : Finset (C × ℕ) :=
  univ.biUnion (fun i => {i} ×ˢ Ico (h i) (p i))

def inventory (p h : C → ℕ) :=
  B.rows.disjSum (surplus p h)

@[simp] theorem mem_surplus {p h : C → ℕ} {u : C × ℕ} :
    u ∈ surplus p h ↔ h u.1 ≤ u.2 ∧ u.2 < p u.1 := by
  cases u; simp [surplus]

def leftOver (p h : C → ℕ) (b : R ⊕ (C × ℕ) → ℕ) (i : C) :=
  range (p i) \ ((Ico (h i) (p i)).image fun t => b (.inr (i,t)) % p i)

variable {p h : C → ℕ} {P d : ℕ}

omit [DecidableEq C] [Fintype C] in
theorem enough (hh : ∀ i, h i ≤ p i) (b : R ⊕ (C × ℕ) → ℕ) (i : C) :
    h i ≤ (leftOver p h b i).card := by
  apply le_trans _ (le_card_sdiff _ _)
  have he := hh i
  rw [card_range]
  apply le_trans _ (Nat.sub_le_sub_left card_image_le _)
  rw [Nat.card_Ico]
  omega

omit [DecidableEq C] [Fintype C] in
theorem trim_exact (hh : ∀ i, h i ≤ p i) (b : R → ℕ) :
    leftOver p h (Sum.elim b Prod.snd) = fun i => range (h i) := by
  funext i
  have he := hh i
  ext x
  rw [leftOver,mem_sdiff,mem_range,mem_range,mem_image]
  constructor
  · intro hx
    by_contra! h'
    exact hx.2 ⟨x,mem_Ico.mpr ⟨h',hx.1⟩,Nat.mod_eq_of_lt hx.1⟩
  · intro hx
    refine ⟨hx.trans_le he, ?_⟩
    rintro ⟨z,hz,hzx⟩
    have := mem_Ico.mp hz
    change z % p i = x at hzx
    rw [Nat.mod_eq_of_lt this.2] at hzx
    omega

variable {B}

theorem divides (hB : B.Fits d) (p h : C → ℕ)
    (i : R ⊕ (C × ℕ)) (hi : i ∈ B.inventory p h) :
    B.moduli p i ∣ volume p d := by
  rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩ | ⟨j,_,rfl⟩
  · exact Nat.mul_dvd_mul (hB j hj) (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
  · exact (dvd_prod_of_mem p (mem_univ j.1)).trans (dvd_mul_left _ d)

theorem is_safe (hp : Fresh P p) (hd : d ∣ P) (hB : B.Fits d) (h : C → ℕ)
    (b : R ⊕ (C × ℕ) → ℕ) (x : ℕ) :
    avoids (B.moduli p) (B.inventory p h) b x ↔
      (fun i => x % p i) ∈ B.kept (leftOver p h b) (read d p b) (x % d) := by
  rw [kept,mem_filter,Fintype.mem_piFinset]
  have hits (r : R) (hr : r ∈ B.rows) :
      x ≡ b (.inl r) [MOD B.moduli p (.inl r)] ↔
      x % d ≡ (read d p b).ink r [MOD B.shared r] ∧
        ∀ i ∈ B.cols r, x % p i = (read d p b).tile r i := by
    change x ≡ b (.inl r) [MOD B.shared r * ∏ i ∈ B.cols r, p i] ↔ _
    rw [hp.partial ((hB r hr).trans hd)]
    simp only [read, Nat.ModEq,Nat.mod_mod_of_dvd _ (hB r hr)]
  constructor
  · intro ha
    constructor
    · intro i
      rw [leftOver,mem_sdiff,mem_image]
      refine ⟨mem_range.mpr (Nat.mod_lt _ (hp.pos i)), ?_⟩
      rintro ⟨z,hz,hzx⟩
      exact ha (.inr (i,z)) (mem_disjSum.mpr (Or.inr
        ⟨(i,z),mem_surplus.mpr (mem_Ico.mp hz),rfl⟩)) hzx.symm
    · exact fun r hr hl hz => ha (.inl r)
        (mem_disjSum.mpr (Or.inl ⟨r,hr,rfl⟩)) ((hits r hr).mpr ⟨hl,hz⟩)
  · rintro ⟨ht,hs⟩ i hi he
    rcases mem_disjSum.mp hi with ⟨r,hr,rfl⟩ | ⟨⟨j,z⟩,hj,rfl⟩
    · exact (hits r hr).mp he |>.elim (hs r hr)
    · exact (mem_sdiff.mp (ht j)).2
        (mem_image.mpr ⟨z,mem_Ico.mpr (mem_surplus.mp hj),he.symm⟩)

theorem count_exact (hp : Fresh P p) (hP : 0 < P) (hd : d ∣ P) (hB : B.Fits d)
    (h : C → ℕ) (b : R ⊕ (C × ℕ) → ℕ) (v : Vector) :
    observe (B.moduli p) (B.inventory p h) (volume p d) (fun x => v (x % d)) b =
      B.cost d v (leftOver p h b) (read d p b) := by
  let F : ℕ → (C → ℕ) → ℕ :=
    fun y z => if z ∈ B.kept (leftOver p h b) (read d p b) y then v y else 0
  refine Eq.trans ?_ ((hp.sum hP hd F).trans ?_)
  · apply sum_congr rfl
    intro x _
    exact if_congr (is_safe hp hd hB h b x) rfl rfl
  · apply sum_congr rfl
    intro y _
    have hs : B.kept (leftOver p h b) (read d p b) y ⊆ box p := by
      intro z hz
      exact Fintype.mem_piFinset.mpr fun i =>
        (mem_sdiff.mp (Fintype.mem_piFinset.mp (mem_filter.mp hz).1 i)).1
    unfold F
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, smul_eq_mul, Nat.mul_comm]

theorem monotone {D E : C → Finset ℕ} (h : ∀ i, D i ⊆ E i) (v : Vector)
    (a : Marks C R) (d : ℕ) : B.cost d v D a ≤ B.cost d v E a := by
  apply sum_le_sum
  intro y _
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨hz,hs⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
    (fun i => h i (Fintype.mem_piFinset.mp hz i)),hs⟩

/-- Transfer a comparison against every arithmetic tail to a comparison
against this board with all its marks still free. -/
theorem transfer {U : Set Vector} {v : Vector} (hP : 0 < P) (hd : d ∣ P)
    (ht : ProbeLe P d U v) (hB : B.Fits d) (h : C → ℕ)
    (a : Marks C R) (ha : ∀ i, a.ink i < d) (ha' : ∀ i j, a.tile i j < h j) :
    ∃ u ∈ U, ∃ (D : C → Finset ℕ) (a' : Marks C R), (∀ i, (D i).card = h i) ∧
      B.cost d u D a' ≤ B.cost d v (fun i => range (h i)) a := by
  obtain ⟨p,hp',hh⟩ := fresh_primes (Nat.mul_pos (by decide : 0 < 2) hP) h
  have hp : Fresh P p :=
    ⟨hp'.pos,hp'.pair,fun i => (hp'.away i).of_dvd_left (dvd_mul_left _ _)⟩
  have hodd : P.Coprime 2 → (volume p d).Coprime 2 := fun ho =>
    (ho.of_dvd_left hd).mul_left ((Nat.Coprime.prod_right (fun i _ =>
      (hp'.away i).of_dvd_left (Nat.dvd_mul_right _ _))).symm)
  have rep (r : R) : ∃ x ∈ range (volume p d), decode p d x = (a.ink r, a.tile r) :=
    (hp.bij hP hd).2.2 (mem_product.mpr ⟨mem_range.mpr (ha r),
      Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ((ha' r i).trans_le (hh i)))⟩)
  choose b _ hb using rep
  let b₀ : R ⊕ (C × ℕ) → ℕ := Sum.elim b Prod.snd
  obtain ⟨u,hu,b',hb'⟩ := ht _ _ _ _ (hp.volume_pos (Nat.pos_of_dvd_of_pos hd hP))
    (hp.shared hd) hodd (divides hB p h) b₀
  choose D hD hD' using fun i => exists_subset_card_eq (enough hh b' i)
  have hr : read d p b₀ = a := by
    have hy : (fun r => b r % d) = a.ink := funext fun r => congrArg Prod.fst (hb r)
    have hz : (fun r i => b r % p i) = a.tile := funext fun r => congrArg Prod.snd (hb r)
    change Marks.mk (fun r => b r % d) (fun r i => b r % p i) = a
    rw [hy,hz]
  rw [count_exact hp hP hd hB, count_exact hp hP hd hB, hr, trim_exact hh b] at hb'
  exact ⟨u,hu,D,_,hD',(monotone hD _ _ _).trans hb'⟩

end Board
end
end Frontier.Grid
