import Frontier.Packing.Rows

/-! A final multiple makes the period exact. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {q d R : ℕ} {n : I → ℕ} {s : Finset I}
    {w : Finset ℕ} {U : Set Vector} {v : Vector}

theorem indexed (n b : I → ℕ) (s : Finset I) (q : ℕ) (v c : Vector)
    (h : ∀ i ∈ s, c (n i) = b i) :
    observe id (s.image n) q v c = observe n s q v b := by
  apply sum_congr rfl
  intro x _
  apply if_congr _ rfl rfl
  unfold avoids
  simp only [forall_mem_image,id_eq]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h _ hi]

theorem from_set (hi : Set.InjOn n (↑s)) (h : Answers d U v id (s.image n) q) :
    Answers d U v n s q := by
  intro b
  have hex (k : ℕ) : ∃ t, ∀ i ∈ s, n i = k → t = b i := by
    by_cases hk : ∃ j ∈ s, n j = k
    · obtain ⟨j,hj,hk'⟩ := hk
      exact ⟨b j,fun i hi' he => congrArg b (hi hj hi' (hk'.trans he.symm))⟩
    · exact ⟨0,fun i hi' he => (hk ⟨i,hi',he⟩).elim⟩
  choose c hc using hex
  obtain ⟨u,hu,f,hf⟩ := h c
  rw [indexed n b s _ _ c (fun i gi => hc _ _ gi rfl),
    indexed n (f ∘ n) s _ _ f (fun _ _ => rfl)] at hf
  exact ⟨u,hu,f ∘ n,hf⟩

theorem top (hq : 0 < q) (hR : 0 < R) (hd : d ∣ q) (hw : ∀ i ∈ w, i ∣ q)
    (b v : Vector) :
    let Z := observe id w q (fun x => v (x%d)) b
    let Z' := observe id (insert (q*R) w) (q*R) (fun x => v (x%d)) b
    (R-1)*Z ≤ Z' ∧ Z' ≤ R*Z := by
  let m := q*R
  let f := rest id w d v b
  have hm := Nat.mul_pos hq hR
  have hf (x) : f x = f (x%q) := by
    have hu : avoids id w b x ↔ avoids id w b (x%q) := by
      unfold avoids
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      rw [Nat.mod_mod_of_dvd _ (show id i ∣ q from hw _ hi)]
    unfold f rest
    rw [Nat.mod_mod_of_dvd _ hd]
    exact if_congr hu rfl rfl
  have ha : total m f = R * total q f := by
    unfold total m
    rw [blocks hq hR]
    have he (z) : (∑ x ∈ range q, f (pack (q*R) q x z)) = ∑ x ∈ range q, f x := by
      apply sum_congr rfl
      intro x hx
      rw [hf (pack (q*R) q x z),show pack (q*R) q x z % q = x from
        Eq.trans (stay hq hR (dvd_refl q) x z) (Nat.mod_eq_of_lt (mem_range.mp hx))]
    simp_rw [he]
    simp
  have hb : saved m m f (b m) ≤ total q f := by
    have hs : saved m m f (b m) = f (b m % m) := by
      unfold saved
      rw [← sum_ite_eq' (range m) (b m % m) f |>.trans
        (ite_eq_left (mem_range.mpr (Nat.mod_lt _ hm)))]
      apply sum_congr rfl
      intro x hx
      exact if_congr (by rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hx)]) rfl rfl
    rw [hs,hf (b m % m)]
    exact single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.mod_lt _ hq))
  have hz : observe id (insert m w) m (fun x => v (x%d)) b = left m m f (b m) := by
    rw [observe,left]
    apply sum_congr rfl
    intro x _
    have hu : avoids id (insert m w) b x ↔ ¬x ≡ b m [MOD m] ∧ avoids id w b x :=
      forall_mem_insert m w (fun j => x % j ≠ b j % j)
    unfold f rest
    simp only [hu]
    split_ifs <;> first | rfl | tauto
  change (R-1)*total q f ≤ observe id (insert m w) m _ b ∧
    observe id (insert m w) m _ b ≤ R*total q f
  rw [hz,Nat.sub_mul,one_mul]
  have hs := (balance m m f (b m)).trans ha
  omega

end
end Frontier.Packing
