import Frontier.Distinct.Letters

/-! The integer objective on a product grid and the arithmetic comparison. -/
namespace Frontier.Detection
open Finset Grid
open scoped Classical
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a : C → ℕ} {P d limit : ℕ} {B : Panel C} {F : Tuning}

structure Labels (C : Type) where
  base : C → ℕ
  digit : C → ℕ
  ink : Ink
  pin : Atom → C → ℕ
  mark : Ink

def Labels.hit (W : Labels C) (B : Panel C) (F : Tuning) (y : ℕ) (z : C → ℕ) (k : ℕ)
    (j : Atom) := y ≡ W.ink j [MOD j.1] ∧ matchAt (B.watch j) (W.pin j) z ∧ k ≡ W.mark j [MOD F.t j]

def Labels.objective (W : Labels C) (B : Panel C) (F : Tuning) (d : ℕ) (p : C → ℕ) (v : Vector) :=
  ∑ y ∈ range d, ∑ z ∈ available p W.base W.digit y, ∑ k ∈ range F.M,
    if ∀ j ∈ B.rows, ¬ W.hit B F y z k j then v y else 0

def Labels.planned (a : C → ℕ) (b : Ink) : Labels C :=
  ⟨a,fun _ => 0,Prod.snd,fun _ _ => 1,b⟩

def Labels.fits (W : Labels C) (d : ℕ) (p : C → ℕ) (F : Tuning) (b : C ⊕ Atom → ℕ) :=
  (∀ i, W.base i = b (.inl i) % d ∧ W.digit i = b (.inl i) % p i) ∧
  ∀ j, W.ink j ≡ b (.inr j) [MOD d] ∧ (∀ i, W.pin j i = b (.inr j) % p i) ∧
    W.mark j ≡ b (.inr j) [MOD F.M]

def Labels.read (d : ℕ) (p : C → ℕ) (b : C ⊕ Atom → ℕ) : Labels C :=
  ⟨fun i => b (.inl i) % d,fun i => b (.inl i) % p i,fun j => b (.inr j),
    fun j i => b (.inr j) % p i,fun j => b (.inr j)⟩

omit [DecidableEq C] [Fintype C] in
theorem Labels.read_fits (d : ℕ) (p : C → ℕ) (F : Tuning) (b : C ⊕ Atom → ℕ) :
    (Labels.read d p b).fits d p F b :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨Nat.ModEq.rfl,fun _ => rfl,Nat.ModEq.rfl⟩⟩

theorem planned_fits (hP : 0 < P) (hd : d ∣ P) (hp : Fresh P p)
    (h₂ : ∀ i, 1 < p i) (ha : Range d a) (b : Ink) (hf : F.Fits B P p limit) :
    ∃ c, (Labels.planned a b).fits d p F c := by
  have he (y : ℕ) (z : C → ℕ) (hz : z ∈ box p) (k : ℕ) :
      ∃ x : ℕ, y % d = x % d ∧ (∀ i, z i = x % p i) ∧ k ≡ x [MOD F.M] := by
    obtain ⟨u,_,hu⟩ := (hp.bij hP hd).2.2 (show (y % d,z) ∈ (↑(range d ×ˢ box p) : Set _) from
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hd hP)),hz⟩)
    let w := Nat.chineseRemainder (hf.far hd) u k
    have hu' : u % d = y % d := congrArg Prod.fst hu
    have hz' : ∀ i, u % p i = z i := fun i => congrFun (congrArg Prod.snd hu) i
    refine ⟨w.val,hu'.symm.trans (w.property.1.of_dvd (dvd_mul_right _ _)).symm,
      fun i => (hz' i).symm.trans (w.property.1.of_dvd ?_).symm,w.property.2.symm⟩
    exact (dvd_mul_left _ d).trans (base_dvd _ _ i)
  choose c hc using fun i => he (a i) (fun _ => 0)
    (Fintype.mem_piFinset.mpr fun j => mem_range.mpr (hp.pos j)) 0
  choose e he' using fun j : Atom => he j.2 (fun _ => 1)
    (Fintype.mem_piFinset.mpr fun i => mem_range.mpr (h₂ i)) (b j)
  exact ⟨Sum.elim c e,fun i => ⟨(Nat.mod_eq_of_lt (ha i)).symm.trans (hc i).1,(hc i).2.1 i⟩,he'⟩

theorem sum_last {q M : ℕ} (hq : 0 < q) (hM : 0 < M) (hc : q.Coprime M) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ range (q*M), f (x%q) (x%M)) = ∑ y ∈ range q, ∑ k ∈ range M, f y k := by
  rw [← sum_product']
  apply sum_bij (fun x _ => (x%q,x%M))
  · intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),mem_range.mpr (Nat.mod_lt _ hM)⟩
  · intro x hx y hy he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨y,k⟩ hy
    obtain ⟨hy,hk⟩ := mem_product.mp hy
    let x := Nat.chineseRemainder hc y k
    refine ⟨x.val % (q*M), mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq hM)), Prod.ext ?_ ?_⟩
    · exact (Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)).trans
        (Eq.trans x.property.1 (Nat.mod_eq_of_lt (mem_range.mp hy)))
    · exact (Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)).trans
        (Eq.trans x.property.2 (Nat.mod_eq_of_lt (mem_range.mp hk)))
  · intro _ _; rfl

theorem Labels.identify {W : Labels C} {b : C ⊕ Atom → ℕ} (hw : W.fits d p F b)
    (hp : Fresh P p) (hd : d ∣ P) (hB : B.Valid d) (hf : F.Fits B P p limit) (x : ℕ) :
    avoids (B.moduli d p F) B.items b x ↔
      (∀ i, W.base i = x % d → x % p i ≠ W.digit i) ∧
      ∀ j ∈ B.rows, ¬W.hit B F (x%d) (fun i => x%p i) (x%F.M) j := by
  have hi (i : C) : x ≡ b (.inl i) [MOD d * p i] ↔
      W.base i = x % d ∧ x % p i = W.digit i := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul ((hp.away i).of_dvd_left hd),
      (hw.1 i).1,(hw.1 i).2]
    exact and_congr eq_comm Iff.rfl
  have hj (j : Atom) (hj : j ∈ B.rows) :
      x ≡ b (.inr j) [MOD j.1 * piece p (B.watch j) * F.t j] ↔
        W.hit B F (x%d) (fun i => x%p i) (x%F.M) j := by
    have hc : (j.1 * piece p (B.watch j)).Coprime (F.t j) :=
      ((hf.far hd).of_dvd_left (Nat.mul_dvd_mul (hB.1 j hj).1 (piece_dvd _ _))).of_dvd_right
        (hf.divides _ hj)
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,piece,hp.partial ((hB.1 j hj).1.trans hd),
      and_assoc,hit,matchAt]
    have h₁ := (hw.2 j).1.of_dvd (hB.1 j hj).1
    have h₂ := (hw.2 j).2.2.of_dvd (hf.divides j hj)
    simp only [Nat.ModEq,Nat.mod_mod_of_dvd _ (hB.1 j hj).1,Nat.mod_mod_of_dvd _ (hf.divides j hj),
      (hw.2 j).2.1,show W.ink j % j.1 = _ from h₁,show W.mark j % F.t j = _ from h₂]
  constructor
  · intro h
    exact ⟨fun i he hh => h (.inl i) (mem_disjSum.mpr (Or.inl ⟨i,mem_univ _,rfl⟩))
      ((hi i).mpr ⟨he,hh⟩),fun j hm ht => h (.inr j) (mem_disjSum.mpr
        (Or.inr ⟨j,hm,rfl⟩)) ((hj _ hm).mpr ht)⟩
  · intro h i hii he
    rcases mem_disjSum.mp hii with ⟨j,_,rfl⟩|⟨j,hj₀,rfl⟩
    · exact ((hi j).mp he).elim (h.1 j)
    · exact h.2 j hj₀ ((hj j hj₀).mp he)

theorem Labels.exact {W : Labels C} {b : C ⊕ Atom → ℕ} (hw : W.fits d p F b)
    (hP : 0 < P) (hp : Fresh P p) (hd : d ∣ P) (hB : B.Valid d)
    (hf : F.Fits B P p limit) (v : Vector) :
    observe (B.moduli d p F) B.items (volume p d * F.M) (fun x => v (x % d)) b =
      W.objective B F d p v := by
  let f (y : ℕ) (z : C → ℕ) (k : ℕ) :=
    if (∀ i, W.base i = y → z i ≠ W.digit i) ∧
        ∀ j ∈ B.rows, ¬W.hit B F y z k j then v y else 0
  let q := volume p d
  let g (x k : ℕ) := f (x%d) (fun i => x % p i) k
  calc
    _ = ∑ x ∈ range (q * F.M), g (x%q) (x%F.M) := by
      apply sum_congr rfl
      intro x _
      unfold g f
      have hh (i : C) : x % q % p i = x % p i := Nat.mod_mod_of_dvd _ ((dvd_mul_left _ d).trans (base_dvd _ _ i))
      simp only [Nat.mod_mod_of_dvd _ (show d ∣ q from dvd_mul_right _ _),
        hh]
      exact if_congr (Labels.identify hw hp hd hB hf x) rfl rfl
    _ = ∑ x ∈ range q, ∑ k ∈ range F.M, g x k :=
      sum_last (hp.volume_pos (Nat.pos_of_dvd_of_pos hd hP)) hf.pos (hf.far hd) g
    _ = ∑ y ∈ range d, ∑ z ∈ box p, ∑ k ∈ range F.M, f y z k :=
      hp.sum hP hd (fun y z => ∑ k ∈ range F.M, f y z k)
    _ = _ := by
      apply sum_congr rfl
      intro y _
      have he : available p W.base W.digit y =
          (box p).filter (fun z => ∀ i, W.base i = y → z i ≠ W.digit i) := by
        ext z
        rw [available_iff,mem_filter]
      rw [he,sum_filter]
      apply sum_congr rfl
      intro z _
      by_cases ha : ∀ i, W.base i = y → z i ≠ W.digit i
      · rw [ite_eq_left ha]
        apply sum_congr rfl
        intro k _
        exact if_congr (and_iff_right ha) rfl rfl
      · simp only [f,ha,false_and,ite_false,sum_const_zero]

end
end Frontier.Detection
