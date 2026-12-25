import Frontier.Hybrid.Lift
import Frontier.Prices
namespace Frontier.Backtrack
open Finset
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}

/-- Replace the low digit by y without searching the high period. -/
def adjust (q d r y : ℕ) :=
  (Hybrid.liftLow q d y + (r%q + q - Hybrid.liftLow q d (r%d)%q)) % q

theorem adjust_pack (hq : 0 < q) (hd : d ∣ q) {r c : ℕ}
    (h : pack q d (r%d) c = r%q) (y : ℕ) :
    adjust q d r y = pack q d y c := by
  let A := Hybrid.liftLow q d (r%d) % q
  have ha : A ≡ low q d (r%d) [MOD q] :=
    (Nat.mod_modEq _ _).trans (Hybrid.agrees hq hd _)
  have he : r%q + q - A ≡ d*c [MOD q] := by
    apply ha.add_left_cancel
    have hh : A ≤ r%q + q := (Nat.mod_lt _ hq).le.trans (Nat.le_add_left _ _)
    rw [Nat.add_sub_of_le hh]
    apply Nat.ModEq.trans _ (show r%q ≡ low q d (r%d) + d*c [MOD q] from
      h ▸ Nat.mod_modEq _ _)
    simp [Nat.ModEq]
  exact (Hybrid.agrees hq hd y).add he

theorem same {a b : I → ℕ} (h : ∀ i ∈ s, a i ≡ b i [MOD n i]) (d : ℕ) :
    profile n s d a = profile n s d b := by
  have he : free n s a = free n s b := by
    funext x
    unfold free
    apply if_congr _ rfl rfl
    unfold avoids
    exact forall_congr' fun i => forall_congr' fun hi => by rw [show a i % n i = b i % n i from h i hi]
  rw [profile,profile,he]

end
end Frontier.Backtrack
