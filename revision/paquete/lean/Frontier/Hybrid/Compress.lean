import Frontier.Hybrid.Charges
import Frontier.Hybrid.Restrict

/-! No target profile is assumed optimal. For any one placement we
obtain a simultaneous no-worse representative under all the budgets. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}

def linkMod (r : I → ℕ) (f : Link I d) := Compact.common r (forget f)

def demands (n : I → ℕ) (t : Finset I) (d : ℕ) (b c : I → ℕ) :=
  (graph n t d b).filter fun f =>
    ¬ c f.1.1 ≡ c f.2.1 [MOD linkMod (rest n d) f]

theorem reduced (n : I → ℕ) (t : Finset I) (d : ℕ) (b c : I → ℕ) :
    ∃ z, Compact.Avoid (linkMod (rest n d)) (demands n t d b c) z ∧
      Compact.Cheap (graph n t d b) z := by
  have hh : Compact.Avoid (linkMod (rest n d)) (demands n t d b c) (fun v => c v.1) :=
    fun _ hf => (mem_filter.mp hf).2
  let S := t ×ˢ (univ : Finset (Option (Fin d)))
  have hs : ∀ f ∈ demands n t d b c, f.1 ∈ S ∧ f.2 ∈ S := by
    intro f hf
    obtain ⟨x,e,he,rfl⟩ := in_graph.mp (mem_filter.mp hf).1
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp (original he)).1
    exact ⟨mem_product.mpr ⟨hi,mem_univ _⟩,mem_product.mpr ⟨hj,mem_univ _⟩⟩
  obtain ⟨z,hz,hc⟩ := finite_compress S hs hh
  exact ⟨z,hz,Compact.cheaper hc (filter_subset _ _)⟩

theorem improve (hn : ∀ i, 0 < n i) {z : Node I d → ℕ}
    (h : Compact.Avoid (linkMod (rest n d)) (demands n t d b c) z) (x : Fin d) :
    Cut.gap (rest n d) t (users n t d b x) (fun i => z (vertex (anchors n t d) x i)) ≤
    Cut.gap (rest n d) t (users n t d b x) c := by
  have hu : users n t d b x ⊆ t := filter_subset _ _
  have hr := Cut.positive hn d
  rw [Layered.stretch hr hu,Layered.stretch hr hu]
  apply Nat.mul_le_mul_left
  apply Compact.monotone hr
  apply Compact.is_nested hr
  intro e he
  obtain ⟨hg,ha⟩ := mem_filter.mp he
  have hh : arc (anchors n t d) x e ∈ demands n t d b c :=
    mem_filter.mpr ⟨in_graph.mpr ⟨x,e,hg,rfl⟩,ha⟩
  exact h _ hh

def Fits (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) (Y : Fin d → I → ℕ) :=
  let L := weight (anchors n t d) a
  L ≤ 2^(shared n t d b).card ∧
    ∀ x : Fin d, L * weight (users n t d b x \ anchors n t d) (Y x) ≤
      2^((shared n t d b).card + (privateEdges n t d b x).card)

noncomputable def cost (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) (x : Fin d) (y : I → ℕ) :=
  Cut.gap (rest n d) t (users n t d b x) (stitch (anchors n t d) a y)

theorem compress (hn : ∀ i, 0 < n i) (t : Finset I) (d : ℕ) (b c : I → ℕ) :
    ∃ a Y, Fits n t d b a Y ∧
      ∀ x : Fin d, cost n t d b a x (Y x) ≤ Cut.gap (rest n d) t (users n t d b x) c := by
  obtain ⟨z,hz,hc⟩ := reduced n t d b c
  refine ⟨fun i => z (i,none),fun x i => z (i,some x),products hn hc,fun x => ?_⟩
  have he : stitch (anchors n t d) (fun i => z (i,none)) (fun i => z (i,some x)) =
      (fun i => z (vertex (anchors n t d) x i)) := by
    funext i
    unfold vertex stitch
    split <;> rfl
  rw [cost,he]
  exact improve hn hz x

end Frontier.Hybrid
