import Frontier.Anchor.Frame

/-! No optimization over graphs. The inputs force the graph of
every optimizer, and the graph is a complete equality test. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {D : Finset ℕ} {G : ℕ → Finset I}
def Target (n : I → ℕ) (s : Finset I) (d : ℕ) (D : Finset ℕ)
    (G : ℕ → Finset I) (a : I → ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a i ≡ a j [MOD (n i).gcd (n j)] ↔ Meet n d D G i j)

theorem necessary (hp : Private n s d) (h : Frame n s d D G) (ha : Optimal n s a) :
    Arranged n s d D G a :=
  fun _ hq _ hs hi _ hj hn => separated hp (h.blocks _ hq) ha hs hi hj hn

theorem edges (hp : Private n s d) (h : Frame n s d D G) (ha : Arranged n s d D G a) :
    Target n s d D G a :=
  fun _ hi _ hj hn => meeting hp h ha hi hj hn

theorem adequate (hp : Private n s d) (h : Frame n s d D G) (ha : Target n s d D G a) :
    Optimal n s a := by
  have hex : ∃ k, ∃ b, (clear n s b).card = k := ⟨_,fun _ => 0,rfl⟩
  obtain ⟨b,hb⟩ := Nat.find_spec hex
  have hb' : Optimal n s b := fun c => hb.trans_le (Nat.find_min' hex ⟨c,rfl⟩)
  have he := edges hp h (necessary hp h hb')
  have hf : Compact.Nested n s a b := by
    intro i hi j hj hh
    by_cases hne : i = j
    · exact hne ▸ Nat.ModEq.rfl
    exact (he _ hi _ hj hne).mpr ((ha _ hi _ hj hne).mp hh)
  exact fun c => (Compact.monotone hp.pos hf).trans (hb' c)

theorem classify (hp : Private n s d) (h : Frame n s d D G) (a : I → ℕ) :
    (Optimal n s a ↔ Arranged n s d D G a) ∧ (Optimal n s a ↔ Target n s d D G a) :=
  ⟨⟨necessary hp h,fun ha => adequate hp h (edges hp h ha)⟩,
    ⟨fun ha => edges hp h (necessary hp h ha),adequate hp h⟩⟩

end
end Frontier.Anchor
