import Frontier.Distinct.Surplus

namespace Frontier.Detection
open Finset
open scoped Classical
noncomputable section

def levels (d : ℕ) := (range (d+1)).filter fun e => e ∣ d

def labels (d : ℕ) (v : Vector) :=
  ((levels d) ×ˢ (live d v)).image fun x => cell x.1 x.2

variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a : C → ℕ} {d e y : ℕ} {B : Panel C} {v u : Vector} {b : Ink}

theorem mem_levels (hd : 0 < d) : e ∈ levels d ↔ e ∣ d :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
    ⟨mem_range_succ_iff.mpr (Nat.le_of_dvd hd h),h⟩⟩

theorem mem_labels (he : e ∈ levels d) (hy : y ∈ live d v) : cell e y ∈ labels d v :=
  mem_image.mpr ⟨(e,y),mem_product.mpr ⟨he,hy⟩,rfl⟩

theorem legal_labels (hd : 0 < d) (v : Vector) : Legal d (labels d v) := by
  intro j hj
  obtain ⟨⟨e,y⟩,h,rfl⟩ := mem_image.mp hj
  have he : e ∣ d := (mem_levels hd).mp (mem_product.mp h).1
  exact ⟨he,Nat.mod_lt _ (Nat.pos_of_dvd_of_pos he hd)⟩

def menu (d : ℕ) (v : Vector) (a : C → ℕ) : Panel C :=
  ⟨labels d v,fun j => univ.filter (fun i => cell j.1 (a i) = j)⟩

omit [DecidableEq C] in
theorem menu_valid (hd : 0 < d) (h : total d p a v < size p) :
    (menu d v a).Valid d := by
  refine ⟨legal_labels hd _,?_,?_⟩
  · intro j hj
    obtain ⟨⟨e,y⟩,h',rfl⟩ := mem_image.mp hj
    obtain ⟨i,hi⟩ := supplied h (mem_product.mp h').2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hi]; rfl⟩⟩
  · intro j _ k _ he hn
    apply disjoint_left.mpr
    intro i hi hk
    have hh : cell j.1 (a i) = j := (mem_filter.mp hi).2
    rw [he] at hh
    exact hn (hh.symm.trans (mem_filter.mp hk).2)

def portion (B : Panel C) (p a : C → ℕ) (v : Vector) (b : Ink) (e y : ℕ) :=
  v y * ∑ j ∈ sources B b e y, restored p a y (B.watch j)

theorem split_score (hd : 0 < d) (hB : B.Valid d) (p a : C → ℕ) (v : Vector) (b : Ink) :
    B.score d p a v b =
      ∑ e ∈ levels d, ∑ y ∈ range d, portion B p a v b e y := by
  unfold Panel.score Panel.part portion sources
  simp only [sum_filter,mul_sum]
  rw [sum_comm, sum_comm (s := levels d)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm (s := levels d)]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single_of_mem j.1 ((mem_levels hd).mpr (hB.1 j hj).1)]
  · have hs : move b j = cell j.1 y ↔ y ≡ b j [MOD j.1] :=
      ⟨fun h => (congrArg Prod.snd h).symm, fun h => Prod.ext rfl (Eq.symm h)⟩
    rw [mul_ite,mul_zero]
    exact if_congr hs.symm rfl rfl
  · intro e _ he
    rw [ite_eq_right (fun h => he (congrArg Prod.fst h).symm),mul_zero]

omit [DecidableEq C] [Fintype C] in
theorem single_source (h : Set.InjOn (move b) (↑B.rows)) {j : Atom}
    (hj : j ∈ B.rows) (he : move b j = cell e y) : sources B b e y = {j} := by
  ext k
  rw [sources,mem_filter,mem_singleton]
  exact ⟨fun hk => h hk.1 hj (hk.2.trans he.symm),by rintro rfl; exact ⟨hj,he⟩⟩

omit [DecidableEq C] [Fintype C] in
theorem one_source (h : Set.InjOn (move b) (↑B.rows)) (hs : seen B b e y) :
    ∃ j ∈ B.rows, move b j = cell e y ∧ sources B b e y = {j} := by
  obtain ⟨j,hj,he⟩ := mem_image.mp hs
  exact ⟨j,hj,he,single_source h hj he⟩

theorem target (hd : 0 < d) (hh : total d p a v < size p) :
    (menu d v a).score d p a v Prod.snd = (levels d).card * (mass d v * size p) := by
  let B := menu d v a
  have hB := menu_valid hd hh
  have hm (j : Atom) (hj : j ∈ B.rows) : move Prod.snd j = j :=
    Prod.ext rfl (Nat.mod_eq_of_lt (hB.1 j hj).2)
  have hi : Set.InjOn (move Prod.snd) (↑B.rows) :=
    fun i hii j hj he => (hm i hii).symm.trans (he.trans (hm j hj))
  rw [split_score hd hB, ← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro e he
  rw [mass,sum_mul]
  apply sum_congr rfl
  intro y hy
  by_cases hv : v y = 0
  · simp [portion,hv]
  · have hj : cell e y ∈ B.rows := mem_labels he (mem_filter.mpr ⟨hy,hv⟩)
    rw [portion, single_source hi hj (hm _ hj),sum_singleton]
    have hw : ∀ i, a i = y → i ∈ B.watch (cell e y) := fun i h =>
      mem_filter.mpr ⟨mem_univ _,by rw [h]; rfl⟩
    rw [restored_eq _ _ _ hw]

end
end Frontier.Detection
