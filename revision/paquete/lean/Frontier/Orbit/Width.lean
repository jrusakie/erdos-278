import Frontier.Orbit.Recover

/-! Exact size of every unquotiented frontier with independent
high moduli. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}

theorem order_iff (h : Private n s d) :
    Below d (profile n s d a) (profile n s d b) ↔ ∀ i ∈ s, a i ≡ b i [MOD (n i).gcd d] := by
  constructor
  · intro hb i hi
    have hh (x) (hx : x < d) : profile n s d a x = profile n s d b x := by
      by_contra he
      have hv : volume d (profile n s d a) < volume d (profile n s d b) :=
        prod_lt_prod₀ (fun _ hz => positive (regular h a) hz)
          (fun z hz => hb z (mem_range.mp hz)) ⟨x,mem_range.mpr hx,lt_of_le_of_ne (hb _ hx) he⟩
      rw [fixed h,fixed h] at hv
      exact (lt_irrefl _ hv)
    have hx := Nat.mod_lt (a i) h.dpos
    have hm := (Nat.mod_modEq (a i) d).of_dvd (Nat.gcd_dvd_right (n i) _)
    exact hm.symm.trans (((hear h hx hx).mp (hh _ hx) i hi).mp hm)
  intro hg x hx
  exact ((hear h hx hx).mpr (fun i hi => ⟨fun he => he.trans (hg i hi),
    fun he => he.trans (hg i hi).symm⟩)).le

abbrev Choice (n : I → ℕ) (s : Finset I) (d : ℕ) := (i : ↥s) → Fin ((n i).gcd d)

def place (x : Choice n s d) (i : I) := if hi : i ∈ s then (x ⟨i,hi⟩).val else 0

def record (h : Private n s d) (a : I → ℕ) : Choice n s d :=
  fun i => ⟨a i % (n i).gcd d,Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ (h.pos _))⟩

theorem congruent (h : Private n s d) (a : I → ℕ) :
    ∀ i ∈ s, place (record h a) i ≡ a i [MOD (n i).gcd d] := by
  intro i hi
  rw [place,dite_eq_left hi]
  exact Nat.mod_modEq _ _

theorem responds (h : Private n s d) (x : Choice n s d)
    (hb : Below d (profile n s d a) (profile n s d (place x))) : record h a = x := by
  funext i
  apply Fin.ext
  have he := (order_iff h).mp hb i.val i.property
  rw [place,dite_eq_left i.property,Nat.ModEq,Nat.mod_eq_of_lt (x i).isLt] at he
  exact he

theorem width [DecidableEq I] {T : Plan I} (ht : T.Valid) (h : Private n T.rows d) :
    (table n T d).length = ∏ i ∈ T.rows, (n i).gcd d := by
  have hc : Fintype.card (Choice n T.rows d) = ∏ i ∈ T.rows, (n i).gcd d := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact prod_coe_sort (s := T.rows) (f := fun i => (n i).gcd d)
  rw [← hc]
  apply le_antisymm
  · exact width_le h.pos ht h.divides place (fun a =>
      ⟨record h a,(order_iff h).mpr (congruent h a)⟩)
  let r (z : Entry I) := record h z.lab
  have hs : (univ : Finset (Choice n T.rows d)) ⊆ (table n T d).toFinset.image r := by
    intro x _
    obtain ⟨z,hz,hb⟩ := complete h.pos T h.divides (place x)
    rw [sound h.pos T ht h.divides hz] at hb
    exact mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,responds h x hb⟩
  rw [← card_univ]
  exact (card_le_card hs).trans (card_image_le.trans (List.toFinset_card_le _))

end
end Frontier.Orbit
