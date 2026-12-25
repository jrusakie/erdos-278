import Frontier.Packing.Top
import Frontier.Packing.Simulate

/-! Testing only sets of large positive integers in their intrinsic
period. One can even require that the period is a member. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {P d k q : ℕ} {w : Finset ℕ} {U : Set Vector} {v : Vector}

def Sets (P d k : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ s : Finset ℕ, (∀ i ∈ s, k < i) → spanOf id s ∈ s → P.gcd (spanOf id s) = d →
    Answers d U v id s (spanOf id s)

theorem rounding {R A B : ℕ} (h : A+1 < R) (he : (R-1)*B ≤ R*A) : B ≤ A := by
  by_contra! h'
  have hu := (Nat.mul_le_mul_left (R-1) h').trans he
  rw [Nat.mul_succ,Nat.sub_mul,one_mul] at hu
  omega

theorem enlarge_period (hp : 0 < P) (h : Sets P d k U v)
    (hq : 0 < q) (hg : P.gcd q = d) (hw : ∀ i ∈ w, i ∣ q)
    (hk : ∀ i ∈ w, k < i) : Answers d U v id w q := by
  intro b
  let C := observe id w q (fun x => v (x%d)) b
  obtain ⟨R,hR,hp'⟩ := Nat.exists_infinite_primes (P+k+C+2)
  have hc := foreign hp hp' (by omega)
  have hn : k < q*R := lt_of_lt_of_le (by omega : k < R) (Nat.le_mul_of_pos_left _ hq)
  have hm : spanOf id (insert (q*R) w) = q*R := by
    refine Nat.dvd_antisymm (lcm_dvd ?_) (dvd_lcm (f := id) (mem_insert_self _ _))
    intro i hi
    rcases mem_insert.mp hi with rfl|hi'
    · exact dvd_refl _
    · exact (hw i hi').trans (dvd_mul_right _ _)
  have hlarge (i) (hi : i ∈ insert (q*R) w) : k < i := by
    rcases mem_insert.mp hi with rfl|hi'
    · exact hn
    · exact hk _ hi'
  have hh := h _ hlarge (by rw [hm]; exact mem_insert_self _ _) (by rw [hm]; exact period hg hc)
  rw [hm] at hh
  obtain ⟨u,hu,f,hf⟩ := hh b
  have hd : d ∣ q := hg ▸ Nat.gcd_dvd_right _ _
  exact ⟨u,hu,f,rounding (by omega : C+1 < R)
    ((top hq hp'.pos hd hw f u).1.trans (hf.trans (top hq hp'.pos hd hw b v).2))⟩

theorem exact_sets (hp : 0 < P) (hd : d ∣ P) :
    Sets P d k U v ↔ PriceLe d U v := by
  constructor
  · intro h
    apply (all_far (k := k) hp hd).mp
    intro I n s q hq hg hs hi hl
    apply from_set hi
    apply enlarge_period hp h hq hg
    · simpa only [forall_mem_image] using hs
    · simpa only [forall_mem_image] using hl
  intro h s hl hm hg
  have hep := Nat.zero_lt_of_lt (hl _ hm)
  exact h.tail _ id s _ hep hg (fun _ hi => dvd_lcm hi)

end
end Frontier.Packing
