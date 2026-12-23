import HalfCompression

/-!
# Reducing the integral optimum when the prices of one edge reach one
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


def cut (H : Graph V) (v : V) : Graph V := H.filter fun F => v ∉ F

theorem in_cut {F : Finset V} : F ∈ cut H v ↔ F ∈ H ∧ v ∉ F := mem_filter

theorem rank_cut (hr : ranked H W r) (v : V) : ranked (cut H v) (W.erase v) r := by
  intro D hd
  obtain ⟨he,hv⟩ := in_cut.mp hd
  obtain ⟨hn,hs,hk⟩ := hr D he
  exact ⟨hn,fun i hi => mem_erase.mpr ⟨fun h => hv (h ▸ hi),hs hi⟩,hk⟩

theorem buy (hr : ranked H W r) (hw : ∀ i, 0 ≤ w i) (v : V) :
    value w H ≤ w v + value w (cut H v) := by
  obtain ⟨G,hg,hc,-⟩ := attained (rank_cut hr v).base w
  have hv : ({v} : Finset V) ∉ G := by
    intro h
    obtain ⟨_,D,hd,hs⟩ := hg.2 _ h
    exact (in_cut.mp hd).2 (singleton_subset_iff.mp hs)
  rw [←hc,show w v + price w G = price w (insert {v} G) by
    unfold price
    rw [sum_insert hv,prod_singleton]]
  refine pay hr.base hw ?_
  intro D hd
  by_cases h : v ∈ D
  · exact ⟨_,mem_insert_self _ _,singleton_nonempty _,singleton_subset_iff.mpr h⟩
  obtain ⟨F,hf,hs⟩ := hg.1 D (in_cut.mpr ⟨hd,h⟩)
  exact ⟨_,mem_insert_of_mem hf,(hg.2 _ hf).1,hs⟩

theorem split (hr : ranked H W r) (hw : ∀ i, 0 ≤ w i)
    (he : E ∈ H) (h : ∀ i ∈ E, 1 ≤ w i) :
    ∃ v ∈ E, w v + value w (cut H v) ≤ value w H := by
  obtain ⟨G,hg,hc,-⟩ := attained hr.base w
  obtain ⟨F,hf,hs⟩ := hg.1 E he
  obtain ⟨v,hv⟩ := (hg.2 _ hf).1
  refine ⟨v,hs hv,?_⟩
  have ha : value w (cut H v) ≤ price w (G.erase F) := by
    refine pay (rank_cut hr v).base hw ?_
    intro D hd
    obtain ⟨L,hl,hd'⟩ := hg.1 D (in_cut.mp hd).1
    exact ⟨L,mem_erase.mpr ⟨fun heq => (in_cut.mp hd).2
      (hd' (heq.symm ▸ hv)),hl⟩,(hg.2 _ hl).1,hd'⟩
  have hb : w v ≤ ∏ i ∈ F, w i := by
    rw [←mul_prod_erase F w hv]
    exact le_mul_of_one_le_right (hw _) (one_le_prod (fun i hi => h i (hs (mem_of_mem_erase hi))))
  rw [←hc]
  unfold price at ha ⊢
  rw [←add_sum_erase G (fun L => ∏ i ∈ L, w i) hf]
  exact add_le_add hb ha

omit [DecidableEq V] in
theorem value_empty (w : V → ℝ) : value w ∅ = 0 := by
  obtain ⟨G,hg,hc,-⟩ := attained (show Based (∅ : Graph V) ∅ by simp [Based]) w
  have h : G = ∅ := eq_empty_iff_forall_notMem.mpr fun F hf => by
    obtain ⟨_,D,hd,_⟩ := hg.2 F hf
    exact notMem_empty _ hd
  simpa [h,price] using hc.symm

end
end Flagship.Containers.Routing.Half.Walk
