import Frontier.PriceRules
import Frontier.Shorten

/-! A finite criterion. Its explicit bound is for decidability and can be
enormous. The answer for the maximum uses the smaller Pareto recursion. -/
namespace Frontier
open Finset Separation
open scoped Classical
noncomputable section

def alphabet (d : ℕ) : Test :=
  ((range (d+1)) ×ˢ (range d)).filter (fun j => j.1 ∣ d ∧ j.2 < j.1)

def catalogue (d : ℕ) := (alphabet d).powerset
abbrev Pattern (d : ℕ) := ↥(catalogue d)

variable {d B : ℕ} {U : Set Vector} {v : Vector}

theorem mem_catalogue (hd : 0 < d) {T : Test} : T ∈ catalogue d ↔ Legal d T := by
  rw [catalogue,mem_powerset]
  constructor
  · intro h j hj
    exact (mem_filter.mp (h hj)).2
  · intro h j hj
    have hh := Nat.le_of_dvd hd (h j hj).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range_succ_iff.mpr hh,
      mem_range.mpr ((h j hj).2.trans_le hh)⟩,h j hj⟩

def column (d : ℕ) (u : Vector) (φ : Ink) (j : Pattern d) : ℕ :=
  response d u φ j.val

theorem weighted (hd : 0 < d) :
    PriceLe d U v ↔ ∀ w : Pattern d → ℕ, ∃ u ∈ U, ∃ φ : Ink,
      dot w (column d u φ) ≤ dot w (column d v Prod.snd) := by
  constructor
  · intro h w
    let s := univ.sigma (fun t : Pattern d => range (w t))
    have he (u : Vector) (φ : Ink) :
        (∑ z ∈ s, response d u φ z.1.val) = dot w (column d u φ) := by
      unfold s
      rw [sum_sigma]
      simp [dot,column]
    obtain ⟨u,hu,φ,hφ⟩ := h.family s (fun z => z.1.val)
      (fun z _ => (mem_catalogue hd).mp z.1.property)
    exact ⟨u,hu,φ,by rwa [he,he] at hφ⟩
  · intro h m T hT
    let a : Fin m → Pattern d := fun i =>
      ⟨T i.val,(mem_catalogue hd).mpr (hT i.val i.isLt)⟩
    let w : Pattern d → ℕ := fun t => (univ.filter fun i => a i = t).card
    have he (u : Vector) (φ : Ink) : dot w (column d u φ) = invoice d u φ m T := by
      unfold invoice
      rw [← Fin.sum_univ_eq_sum_range, ← sum_fiberwise univ a]
      apply sum_congr rfl
      intro t _
      conv_lhs => unfold w; rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro i hi
      rw [← (mem_filter.mp hi).2]
      rfl
    obtain ⟨u,hu,φ,hφ⟩ := h w
    exact ⟨u,hu,φ,by rwa [he,he] at hφ⟩

def paints (d : ℕ) : Finset Ink :=
  (Fintype.piFinset fun t : ↥(alphabet d) => range t.val.1).image
    (fun f j => if hj : j ∈ alphabet d then f ⟨j,hj⟩ else 0)

def weights (d B : ℕ) : Finset (Pattern d → ℕ) :=
  Fintype.piFinset (fun _ => range (cutoff (Fintype.card (Pattern d)) B))

def FiniteTest (d B : ℕ) (U : Set Vector) (v : Vector) : Prop :=
  ∀ w ∈ weights d B, ∃ u ∈ U, ∃ φ ∈ paints d,
    dot w (column d u φ) ≤ dot w (column d v Prod.snd)

theorem paint_normal (φ : Ink) (d : ℕ) :
    ∃ ψ ∈ paints d, ∀ u, column d u ψ = column d u φ := by
  let f : ↥(alphabet d) → ℕ := fun t => φ t.val % t.val.1
  let ψ : Ink := fun j => if hj : j ∈ alphabet d then f ⟨j,hj⟩ else 0
  refine ⟨ψ,mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr ?_,rfl⟩,?_⟩
  · intro t
    have ht := (mem_filter.mp t.property).2.2
    exact mem_range.mpr (Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt ht))
  · intro u
    funext j
    unfold column response
    apply sum_congr rfl
    intro y _
    apply if_congr _ rfl rfl
    unfold Miss
    refine forall_congr' (fun k => forall_congr' fun hk => ?_)
    have hm : k ∈ alphabet d := (mem_powerset.mp j.property) hk
    simp only [ψ, dite_eq_left hm, f, Nat.ModEq, Nat.mod_mod]

def mass (d : ℕ) (v : Vector) := ∑ y ∈ range d, v y

theorem column_le {u : Vector} (h : mass d u ≤ B) (φ : Ink) (t : Pattern d) :
    column d u φ t ≤ B := by
  apply le_trans _ h
  unfold column response mass
  apply sum_le_sum
  intro y _
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- U is a finite menu in the application. This bound even works
uniformly for sets of arbitrary size with the given mass bound. -/
theorem finite_prices (hd : 0 < d) (hu : ∀ u ∈ U, mass d u ≤ B) (hv : mass d v ≤ B) :
    PriceLe d U v ↔ FiniteTest d B U v := by
  rw [weighted hd]
  constructor
  · intro h w _
    obtain ⟨u,he,φ,hφ⟩ := h w
    obtain ⟨ψ,hψ,ha⟩ := paint_normal φ d
    exact ⟨u,he,ψ,hψ,by rwa [ha]⟩
  · intro h
    by_contra! h'
    let g : ↥U × Ink → Pattern d → ℕ := fun k => column d k.1.val k.2
    have hg : ∀ k t, g k t ≤ B := fun k => column_le (hu k.1.val k.1.property) _
    have hf := column_le hv Prod.snd
    obtain ⟨w,hw⟩ := h'
    obtain ⟨l,hl,he⟩ := bounded hf hg ⟨w,fun k => hw _ k.1.property k.2⟩
    obtain ⟨u,hu,φ,_,hφ⟩ := h l (Fintype.mem_piFinset.mpr (fun t => mem_range.mpr (hl t)))
    exact (not_lt_of_ge hφ) (he (⟨u,hu⟩,φ))

variable {I : Type*}

theorem profile_mass (n : I → ℕ) (s : Finset I) (hd : 0 < d) (a : I → ℕ) :
    mass d (profile n s d a) ≤ spanOf n s := by
  unfold mass profile project
  rw [sum_comm]
  apply le_trans (b := ∑ _x ∈ range (spanOf n s), 1)
  · apply sum_le_sum
    intro x _
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt _ hd))]
    unfold free
    split <;> decide
  · simp

theorem finite_profile_test (n : I → ℕ) (s : Finset I) (hd : 0 < d)
    (M : Set (I → ℕ)) (a : I → ℕ) :
    PriceLe d (profile n s d '' M) (profile n s d a) ↔
      FiniteTest d (spanOf n s) (profile n s d '' M) (profile n s d a) := by
  refine finite_prices hd ?_ (profile_mass n s hd a)
  rintro _ ⟨b,_,rfl⟩
  exact profile_mass n s hd b

end
end Frontier
