import Frontier.Barrier.Force

/-! No small universal menu of unmodified prefix witnesses even with
two interface cells, one new distinct row and an even prefix period. -/
namespace Frontier.Barrier
open Finset
open scoped Classical
noncomputable section

def bound (m : ℕ) := 8 * width m ^ 8

/-- All the displayed conditions restrict the allowed questions.
Every question asks about only one additional row. -/
def Allowed (s : Finset ℕ) (q : ℕ) :=
  q ≤ bound s.card ∧ q ∉ s ∧ Independent (insert q s) ∧
  Set.InjOn row (↑(insert q s)) ∧ (spanOf row s).gcd (row q) = 2

def Ready (s : Finset ℕ) (M : Finset (ℕ → ℕ)) :=
  ∀ q, Allowed s q → ∃ x ∈ M, ∃ y : ℕ → ℕ, (∀ p ∈ s, y p % 2 = x p % 2) ∧
    ∀ z, (clear row (insert q s) y).card ≤ (clear row (insert q s) z).card

def shapes (s : Finset ℕ) (M : Finset (ℕ → ℕ)) :=
  M.image (fun x => cut s x 0) ∪ M.image (fun x => cut s x 1)

variable {m R h q : ℕ} {s a : Finset ℕ} {M : Finset (ℕ → ℕ)}

theorem allowed (hc : Cluster m R s) (hs : s.Nonempty) (ht : Target m R h q s) : Allowed s q := by
  obtain ⟨hi,hq⟩ := clean hc ht
  refine ⟨?_,hq,hi,?_,overlap hi hs hq⟩
  · rw [hc.size,bound]
    exact ht.small.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc.upper 2)).trans_eq (by ring))
  · intro p hp r hr he
    rw [twice (hi.large p hp),twice (hi.large r hr)] at he
    omega

theorem present {x : ℕ → ℕ} (hx : x ∈ M) {y : ℕ → ℕ} (he : ∀ p ∈ s, y p % 2 = x p % 2)
    {z : ℕ} (hz : z < 2) : cut s y z ∈ shapes s M := by
  have hh : cut s y z = cut s x z := filter_congr (fun p hp => by rw [he p hp])
  rw [hh]
  rcases (show z=0 ∨ z=1 by omega) with rfl|rfl
  · exact mem_union_left _ (mem_image_of_mem _ hx)
  · exact mem_union_right _ (mem_image_of_mem _ hx)

theorem needed (hc : Cluster m R s) (hs : s.Nonempty) (hM : Ready s M)
    (ha : a ⊆ s) : a ∈ shapes s M := by
  obtain ⟨b,hb',ho,h,hh,hle,he⟩ := orient hc hs ha
  obtain ⟨q,ht⟩ := target hc hh hle
  obtain ⟨x,hx,y,hy,hopt⟩ := hM q (allowed hc hs ht)
  have heq : b = side s q y := by
    by_contra hn
    exact (hopt _).not_gt (forces hc hb' ht hle he y hn)
  unfold side at heq
  have hz : 1 - y q % 2 < 2 := by omega
  rcases ho with rfl|hb''
  · rw [heq]
    exact present hx hy hz
  · have hh' : a = cut s y (1-(1-y q%2)) := by
      rw [← cut_complement _ _ hz,← heq,hb'',Finset.sdiff_sdiff_eq_self ha]
    rw [hh']
    exact present hx hy (by omega)

theorem barrier (hc : Cluster m R s) (hs : s.Nonempty)
    (hM : Ready s M) : 2^m ≤ 2*M.card := by
  have hall : s.powerset ⊆ shapes s M := by
    intro a ha
    exact needed hc hs hM (mem_powerset.mp ha)
  have he := card_le_card hall
  rw [card_powerset,hc.size] at he
  unfold shapes at he
  exact he.trans ((card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (two_mul _).symm))

theorem exponential (m : ℕ) (hm : 0 < m) :
    ∃ s : Finset ℕ, s.card = m ∧
      (∀ p ∈ s, p.Prime ∧ p ≤ bound m) ∧
      (∃ q, Allowed s q) ∧
      (∀ M, Ready s M → 2^m ≤ 2*M.card) := by
  obtain ⟨R,s,hc⟩ := cluster m
  have hs : s.Nonempty := card_pos.mp (hc.size ▸ hm)
  refine ⟨s,hc.size,?_,?_,fun _ h => barrier hc hs h⟩
  · intro p hp
    obtain ⟨h₀,_,h₁⟩ := hc.short p hp
    refine ⟨h₀,?_⟩
    have hb := hc.bounds.2.2.1
    have he := hc.upper
    have hh : width m^4 ≤ width m^8 :=
      Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 10) (lower_width _)) (by decide)
    unfold bound
    omega
  · have h₁ := Nat.mul_pos hm ((lt_of_lt_of_le (by decide : 0 < 10) (lower_width m)).trans_le hc.bounds.2.2.1)
    obtain ⟨q,ht⟩ := target hc (by decide : 0 < 1) h₁
    exact ⟨q,allowed hc hs ht⟩

end
end Frontier.Barrier
