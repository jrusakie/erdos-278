import Frontier.Seal.Joined

/-! Arrange witnesses of all low classes. If the input already
contains such labels, the extra markers can be omitted. -/
namespace Frontier.Seal
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {s t u : Finset ℕ} {a b c : Vector} {d k : ℕ}

def Marked (s : Finset ℕ) (d : ℕ) (a : Vector) :=
  ∀ e, e ∣ d → ∀ z < e, ∃ i ∈ s, low d i = e ∧ a i = z

theorem markers (h : Private Family.size s d) (a : Vector) (k : ℕ) :
    ∃ t b, Extra s t d k ∧ Marked (s ∪ t) d b ∧ ∀ i ∈ s, b i = a i := by
  let I := ↥(alphabet d)
  let e (i : I) := i.val.1
  let z (i : I) := i.val.2
  have hd : 0 < d := h.dpos
  have ha (i : I) : e i ∣ d := (mem_filter.mp i.property).2.1
  have he (i : I) := Nat.pos_of_dvd_of_pos (ha i) hd
  have slot (j) (hj : j ∣ d) (x) (hx : x < j) : (j,x) ∈ alphabet d := by
    have hu := Nat.le_of_dvd hd hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hu),
      mem_range.mpr (hx.trans_le hu)⟩,hj,hx⟩
  obtain ⟨p,hp,hk,hin⟩ := Prescribe.choose_primes I (P s+k)
  let m (i : I) := e i * p i
  let t := univ.image m
  have away (i : I) : (p i).Coprime (P s) :=
    (hp i).coprime_iff_not_dvd.mpr fun hh => (hk i).not_ge
      ((Nat.le_of_dvd (span_pos Family.positive s) hh).trans (Nat.le_add_right _ _))
  have hl (i : I) : Family.size (m i) = m i :=
    max_eq_right (mul_pos (he i) (hp i).pos)
  have hlo (i : I) : low d (m i) = e i := by
    rw [low,lowSize,hl,show m i = e i * p i from rfl,((away i).of_dvd_right h.divides).gcd_mul_right_cancel,Nat.gcd_eq_left (ha i)]
  have hhi (i : I) : high d (m i) = p i := by
    unfold high rest
    rw [show (Family.size (m i)).gcd d = e i from hlo i,hl,show m i = e i * p i from rfl,Nat.mul_div_cancel_left _ (he i)]
  have hm : Function.Injective m := fun i j heq =>
    hin ((hhi i).symm.trans ((congrArg (high d) heq).trans (hhi j)))
  have far (x) (hx : x ∈ t) : P s + k < x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hk i).trans_le (Nat.le_mul_of_pos_left _ (he _))
  have hst := far_away (k := P s+k) (s := s) (Nat.le_add_right _ _) far
  let b := Function.extend m z a
  refine ⟨t,b,⟨fun i hi => (Nat.le_add_left _ _).trans_lt (far i hi),hst,
    ⟨Family.positive,?_,?_,?_⟩,?_⟩,?_,?_⟩
  · let i : I := ⟨(d,0),slot d (dvd_refl _) 0 hd⟩
    have hh : Family.size (m i) ∣ spanOf Family.size t := dvd_lcm (mem_image_of_mem m (mem_univ i))
    rw [hl] at hh
    exact (dvd_mul_right d (p i)).trans hh
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    change 1 < high d (m i)
    rw [hhi]
    exact (hp i).one_lt
  · intro x hx y hy hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    change (high d (m i)).Coprime (high d (m j))
    rw [hhi,hhi]
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (hin.ne (fun hh => hn (congrArg _ hh)))
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [hhi]
    exact away i
  · intro j hj x hx
    let i : I := ⟨(j,x),slot j hj x hx⟩
    exact ⟨m i,mem_union_right _ (mem_image_of_mem _ (mem_univ i)),hlo _,hm.extend_apply z a i⟩
  intro i hi
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨j,rfl⟩
  exact disjoint_left.mp hst hi (mem_image_of_mem _ (mem_univ _))

end
end Frontier.Seal
