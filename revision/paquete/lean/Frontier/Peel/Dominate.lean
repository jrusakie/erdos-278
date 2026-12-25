import Frontier.Peel.Tree

/-! Any proposed placement is dominated by a branch of the tree.
The same placement is used for every pending pair. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*}

def Beats (G : Edges I) (n b a : I → ℕ) :=
  ∀ i j, (i,j) ∈ G → b i ≡ b j [MOD (n i).gcd (n j)] → a i ≡ a j [MOD (n i).gcd (n j)]

def Rough (r : ℕ) (n : I → ℕ) :=
  ∀ i, ∀ p : ℕ, p.Prime → p ≤ r → ¬ p ∣ n i

variable {q d T : ℕ} {a b x y u v n : I → ℕ} {G : Edges I} {l : List Stage}

theorem beats_join (hn : ∀ i, 0 < n i) (hq : 0 < q) (hs : ∀ i, n i ∣ q)
    (hd : d ∣ q) (ha : ∀ i, pack q d (x i) (y i) = a i % q)
    (hx : remain G n d u ⊆ remain G n d x) (hy : Beats (remain G n d u) (rest n d) v y) :
    Beats G n (join q d u v) a := by
  intro i j he hm
  have hh := (Nat.gcd_dvd_left (n i) (n j)).trans (hs i)
  have heq := residual_pair (hn i) (hn j) (Nat.pos_of_dvd_of_pos hd hq)
  unfold join at hm
  rw [pack_iff hq hd hh,heq] at hm
  have hu := mem_remain.mpr ⟨he,hm.1⟩
  have hv := hy i j hu hm.2
  have hw : pack q d (x i) (y i) ≡ pack q d (x j) (y j) [MOD (n i).gcd (n j)] := by
    rw [pack_iff hq hd hh,heq]
    exact ⟨(mem_remain.mp (hx hu)).2,hv⟩
  rw [ha,ha] at hw
  exact ((Nat.mod_modEq _ _).symm.of_dvd hh).trans (hw.trans ((Nat.mod_modEq _ _).of_dvd hh))

variable [Fintype I]

theorem rank_beats (hG : Simple G) (hr : Rough (Fintype.card I) n)
    (a : I → ℕ) : Beats G n rank a := by
  intro i j he hv
  by_cases hg : (n i).gcd (n j) = 1
  · rw [hg]; exact Nat.modEq_one
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg
  have hu : Fintype.card I < p :=
    lt_of_not_ge fun hl => hr i p hp hl (hd.trans (Nat.gcd_dvd_left _ _))
  have hl (k : I) : rank k < p := (Fintype.equivFin I k).isLt.trans hu
  have h := (hv.of_dvd hd).eq_of_lt_of_lt (hl i) (hl j)
  exact ((hG i j he).1 ((Fintype.equivFin I).injective (Fin.ext h))).elim

theorem tree_cover (hl : PlanOk T (Fintype.card I) l)
    (hn : ∀ i, 0 < n i) (hq : 0 < q) (hs : ∀ i, n i ∣ q)
    (hw : weight l ∣ q) (hr : Rough (Fintype.card I) (rest n (weight l)))
    (hG : Simple G) (a : I → ℕ) :
    ∃ b ∈ tree l G n q, Beats G n b a := by
  induction l generalizing q G a n with
  | nil =>
    have he : rest n (weight []) = n := by funext i; simp [rest,weight]
    rw [he] at hr
    exact ⟨rank,List.mem_singleton_self _,rank_beats hG hr a⟩
  | cons c l ih =>
    have hc := hl c List.mem_cons_self
    have ht : PlanOk T (Fintype.card I) l := fun _ h => hl _ (List.mem_cons_of_mem _ h)
    have hd := radix_pos hc
    change radix c * weight l ∣ q at hw
    have hq' := (dvd_mul_right _ _).trans hw
    let x := fun i => a i % radix c
    choose y _ hy using fun i => pack_repr hq hq' (a i)
    obtain ⟨u,hu,he⟩ := options_cover hG hn hc (a := x) (fun _ => Nat.mod_lt _ hd)
    have hw' : weight l ∣ q / radix c := (Nat.dvd_div_iff_mul_dvd hq').mpr hw
    have hr' : Rough (Fintype.card I) (rest (rest n (radix c)) (weight l)) := by
      rw [rest_next hn hd (weight_pos ht)]
      exact hr
    obtain ⟨v,hv,hv'⟩ := ih ht (fun i => residual_pos (hn i) (radix c))
      (Nat.div_pos (Nat.le_of_dvd hq hq') hd) (fun i => rest_dvd hq' (hs i))
      hw' hr' (simpler hG n (radix c) u) y
    refine ⟨join q (radix c) u v,?_,beats_join hn hq hs hq' hy he hv'⟩
    rw [tree,List.mem_flatMap]
    exact ⟨u,mem_toList.mpr hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩

end
end Frontier.Peel
