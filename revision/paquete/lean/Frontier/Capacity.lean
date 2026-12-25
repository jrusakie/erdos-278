import Frontier.Semantics

/-! A direct bound for individual rows against a partly solved block.
The count is in points, before dividing by the period. -/
namespace Frontier.Points
open Finset

abbrev Cells := Finset ℕ

def fibre (S : Cells) (n a : ℕ) := S.filter fun x => x % n = a % n

def remove (S : Cells) (n a : ℕ) := S.filter fun x => x % n ≠ a % n

def expand (S : Cells) (p L : ℕ) := (range L).filter fun x => x % p ∈ S

variable {S T : Cells} {p L n a b k : ℕ}

theorem accounting (S : Cells) (n a : ℕ) :
    (fibre S n a).card + (remove S n a).card = S.card :=
  card_filter_add_card_filter_not _

theorem sub_remove (S : Cells) (n a : ℕ) : remove S n a ⊆ S := filter_subset _ _

theorem sub_fibre (S : Cells) (n a : ℕ) : fibre S n a ⊆ S := filter_subset _ _

theorem inside (S : Cells) (p L : ℕ) : expand S p L ⊆ range L := filter_subset _ _

theorem fibre_mono (h : S ⊆ T) (n a : ℕ) :
    (fibre S n a).card ≤ (fibre T n a).card :=
  card_le_card (filter_subset_filter _ h)

theorem fibre_le (S : Cells) (n a : ℕ) :
    (fibre S n a).card ≤ S.card := card_le_card (sub_fibre _ _ _)

theorem capacity (hS : S ⊆ range L) (hd : n ∣ L) (hn : 0 < n) (a : ℕ) :
    (fibre S n a).card ≤ L/n := by
  apply (fibre_mono hS n a).trans_eq
  rw [fibre, card_filter]
  exact constant_project hd (Nat.mod_lt _ hn)

theorem expand_card (hS : S ⊆ range p) (hp : p ∣ L) :
    (expand S p L).card = L/p * S.card := by
  calc
    _ = ∑ y ∈ S, ∑ x ∈ range L, if x % p = y then 1 else 0 := by
      rw [expand,card_filter,sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_ite_eq]
    _ = ∑ _y ∈ S, L/p :=
      sum_congr rfl fun y hy => constant_project hp (mem_range.mp (hS hy))
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- At the joint period an exterior row can take exactly one point
above each surviving point in its compatibility fibre. -/
theorem intercept (hS : S ⊆ range p) (hp : 0 < p) (hn : 0 < n)
    (hL : L = p.lcm n) (a : ℕ) :
    (fibre (expand S p L) n a).card = (fibre S (p.gcd n) a).card := by
  subst L
  refine card_bij (fun x _ => x % p) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hl,ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hl).2, ((Nat.mod_modEq x p).of_dvd
      (Nat.gcd_dvd_left p n)).trans ((show x ≡ a [MOD n] from ha).of_dvd (Nat.gcd_dvd_right _ _))⟩
  · intro x hx y hy he
    obtain ⟨hl,hx⟩ := mem_filter.mp hx
    obtain ⟨hr,hy⟩ := mem_filter.mp hy
    exact (Nat.mod_lcm (show x ≡ y [MOD p] from he)
      (show x ≡ y [MOD n] from hx.trans hy.symm)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hl).1) (mem_range.mp (mem_filter.mp hr).1)
  · intro y hy
    obtain ⟨h,hh⟩ := mem_filter.mp hy
    have hc : y ≡ a [MOD p.gcd n] := hh
    let x := Nat.chineseRemainder' hc
    have he : x.val % p = y := Eq.trans x.property.1 (Nat.mod_eq_of_lt (mem_range.mp (hS h)))
    exact ⟨x.val, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.chineseRemainder'_lt_lcm hc hp.ne' hn.ne'), he.symm ▸ h⟩,
      x.property.2⟩,he⟩

theorem disjoint_cost (h : a % n ≠ b % n) (S : Cells) :
    (fibre S n a).card + (fibre S n b).card ≤ S.card := by
  have he : Disjoint (fibre S n a) (fibre S n b) :=
    disjoint_left.mpr fun _ hl hr => h (((mem_filter.mp hl).2).symm.trans (mem_filter.mp hr).2)
  rw [← card_union_of_disjoint he]
  exact card_le_card (union_subset (sub_fibre _ _ _) (sub_fibre _ _ _))

theorem finer (hd : k ∣ n) (S : Cells) (a : ℕ) :
    (fibre S n a).card ≤ (fibre S k a).card :=
  card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    Nat.ModEq.of_dvd hd (mem_filter.mp h).2⟩

theorem debit (hd : k ∣ n) (ha : b % k = a % k) (S : Cells) :
    (fibre S n a).card + (fibre (remove S n a) k b).card = (fibre S k b).card := by
  have he : fibre (fibre S k b) n a = fibre S n a := by
    ext x
    simp only [fibre,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,
      Eq.trans (Nat.ModEq.of_dvd hd h.2) ha.symm⟩,h.2⟩⟩
  have hr : remove (fibre S k b) n a = fibre (remove S n a) k b := by
    ext x
    simp only [remove,fibre,mem_filter]
    tauto
  rw [← he, ← hr]
  exact accounting _ _ _

theorem fibre_remove (S : Cells) (n a k b : ℕ) :
    fibre (remove S n a) k b = remove (fibre S k b) n a := by
  ext x
  simp only [remove,fibre,mem_filter]
  tauto

theorem fibre_expand (hk : k ∣ p) (S : Cells) (L b : ℕ) :
    fibre (expand S p L) k b = expand (fibre S k b) p L := by
  ext x
  simp only [fibre,expand,mem_filter,Nat.mod_mod_of_dvd _ hk,and_assoc]

end Frontier.Points
