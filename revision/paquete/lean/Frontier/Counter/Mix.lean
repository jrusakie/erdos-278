import Frontier.Counter.Four
namespace Frontier.Counter
open Finset
open scoped Classical
noncomputable section

def one (P : Prop) : ℕ := if P then 1 else 0
theorem pay (P : Prop) (n : ℕ) : (if P then n else 0) = one P * n := by
  by_cases h : P <;> simp [h,one]

theorem mono {P Q : Prop} (h : P → Q) : one P ≤ one Q := by
  by_cases hp : P
  · simp [one,hp,h hp]
  simp [one,hp]

theorem both {P Q X Y : Prop} (h : P → Y) (k : Q → Y) (j : P → Q → X) :
    one P + one Q ≤ one X + one Y := by
  by_cases hp : P
  · by_cases hq : Q
    · simp [one,hp,hq,h hp,j hp hq]
    simp [one,hp,hq,h hp]
  simpa [one,hp] using (mono k).trans (Nat.le_add_left _ (one X))

theorem combined (T : Test) (ht : Legal 4 T) :
    response 4 u first T + 3*response 4 z second T ≤ 4*response 4 v Prod.snd T := by
  have ha : Miss T first 0 → Miss T Prod.snd 0 :=
    fun m j h g => m j h ((point j (ht j h)).1 g)
  have hb : Miss T first 2 → Miss T Prod.snd 3 :=
    fun m j h g => m j h (((point j (ht j h)).2.1 g).1)
  have hc : Miss T second 0 → Miss T Prod.snd 2 :=
    fun m j h g => m j h ((point j (ht j h)).2.2.1 g)
  have hd : Miss T second 1 → Miss T Prod.snd 3 :=
    fun m j h g => m j h (((point j (ht j h)).2.1 g).2)
  have he : Miss T second 3 → Miss T Prod.snd 1 :=
    fun m j h g => m j h ((point j (ht j h)).2.2.2.1 g)
  have hj : Miss T first 2 → Miss T second 1 → Miss T Prod.snd 0 :=
    fun m n j h g => ((point j (ht j h)).2.2.2.2 g).elim (m j h) (n j h)
  have h₁ := mono ha
  have h₂ := mono hc
  have h₃ := mono he
  have h₄ := both hb hd hj
  simp only [response,sum_range_succ,sum_range_zero,u,z,v,four,pay]
  omega

theorem cheaper : PriceLe 4 U v := by
  intro m T hT
  have hh : invoice 4 u first m T + 3*invoice 4 z second m T ≤
      4*invoice 4 v Prod.snd m T := by
    rw [invoice,invoice,invoice,mul_sum,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i hi => combined _ (hT i (mem_range.mp hi))
  by_cases h : invoice 4 u first m T ≤ invoice 4 v Prod.snd m T
  · exact ⟨u,by simp [U],first,h⟩
  exact ⟨z,by simp [U],second,by omega⟩

end
end Frontier.Counter
