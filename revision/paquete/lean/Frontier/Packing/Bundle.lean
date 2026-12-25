import Frontier.Packing.Charge

/-! Replace one occurrence of m by the distinct rows m*t.
The left summand of the index type is unchanged. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {D q d m : ℕ} {s : Finset I} {w : Finset ℕ}
    {n : I → ℕ} {a c : Vector} {b : I ⊕ ℕ → ℕ}

def join (n : I → ℕ) (m : ℕ) : I ⊕ ℕ → ℕ := Sum.elim n (fun t => m*t)

def pivot (q D : ℕ) (f : I → ℕ) (a c : Vector) : I ⊕ ℕ → ℕ :=
  Sum.elim f (fun t => pack (q*D) q (a t) (c t))

def rest (n : I → ℕ) (s : Finset I) (d : ℕ) (v : Vector) (f : I → ℕ) : Vector :=
  fun x => if avoids n s f x then v (x%d) else 0

def lifted (n : I → ℕ) (s : Finset I) (q d m D : ℕ) (w : Finset ℕ)
    (v : Vector) (b : I ⊕ ℕ → ℕ) :=
  observe (join n m) (s.disjSum w) (q*D) (fun x => v (x%d)) b

theorem clear_tile (hq : 0 < q) (hD : 0 < D) (hc : q.Coprime D)
    (hm : m ∣ q) (hs : ∀ i ∈ s, n i ∣ q) (hw : ∀ t ∈ w, t ∣ D)
    (hb : ∀ t ∈ w, b (.inr t) ≡ pack (q*D) q (a t) (c t) [MOD m*t])
    (x z : ℕ) :
    avoids (join n m) (s.disjSum w) b (pack (q*D) q x z) ↔
      avoids n s (b ∘ Sum.inl) x ∧ missed m w a c x z := by
  constructor
  · intro h
    refine ⟨fun i hi hi' => h _ (inl_mem_disjSum.mpr hi) ((stay hq hD (hs _ hi) x z).trans hi'),
      fun t ht ht' => h _ (inr_mem_disjSum.mpr ht)
        (((Packing.split hq hD hc hm (hw _ ht) _ _ _ _).mpr ht').trans (hb t ht).symm)⟩
  · rintro ⟨h,h'⟩ j hj he
    rcases mem_disjSum.mp hj with ⟨i,hi,rfl⟩|⟨t,ht,rfl⟩
    · exact h _ hi ((stay hq hD (hs _ hi) x z).symm.trans he)
    · exact h' _ ht ((Packing.split hq hD hc hm (hw _ ht) _ _ _ _).mp
        ((show pack (q*D) q x z ≡ b (.inr t) [MOD m*t] from he).trans (hb _ ht)))

theorem unpack (hq : 0 < q) (hD : 0 < D) (hc : q.Coprime D) (hd : d ∣ q)
    (hm : m ∣ q) (hs : ∀ i ∈ s, n i ∣ q) (hw : ∀ t ∈ w, t ∣ D)
    (hb : ∀ t ∈ w, b (.inr t) ≡ pack (q*D) q (a t) (c t) [MOD m*t]) (v : Vector) :
    lifted n s q d m D w v b = cost q D m w (rest n s d v (b ∘ Sum.inl)) a c := by
  rw [lifted,observe,blocks hq hD,cost]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  rw [show pack (q*D) q x z % d = x%d from stay hq hD hd x z]
  have h := clear_tile hq hD hc hm hs hw hb x z
  simp only [rest,h]
  split_ifs <;> first | rfl | tauto

end
end Frontier.Packing
