import ReuseModel

/-!
# Removing repetitions from an integral cover
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {L : Finset (V × Fin m) → Prop}
variable {O M K D₀ : Finset (V × Fin m)} {J₀ : Graph (V × Fin m)}

theorem descend (hb : Based H W) (hq : 0 ≤ q) (hs : Simple H L)
    (hc : CardOK L O (sheet m W) K J₀) :
    ∃ G, Covers G H ∧ bill q G ≤ q*(downstairs K).card + bill q J₀ := by
  let B := (downstairs K).image (fun v => ({v} : Finset V))
  let A := B ∪ extract J₀
  have hi : Injective (fun v : V => ({v} : Finset V)) := by
    intro v w hv
    simpa using hv
  have hB : bill q B = q*(downstairs K).card := by
    rw [bill_sum,sum_image hi.injOn]
    simp [mul_comm]
  have h₁ : bill q A ≤ q*(downstairs K).card + bill q J₀ :=
    (subadd (q:=fun _ => q) (fun _ => hq) B (extract J₀)).trans
      (add_le_add hB.le (extract_cost _ hq))
  have h₂ : Based A (downstairs K ∪ downstairs O) := by
    intro E he
    rcases mem_union.mp he with h|h
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact ⟨singleton_nonempty _,singleton_subset_iff.mpr (mem_union_left _ hv)⟩
    obtain ⟨F,hf,rfl⟩ := mem_image.mp h
    have hF := hc.2.1 F (mem_filter.mp hf).1
    exact ⟨image_nonempty.mpr hF.1,(image_subset_image hF.2).trans subset_union_right⟩
  have h₃ : ∀ X ⊆ W, Legal A X → Legal H X := by
    intro X hX hA E he hh
    obtain ⟨D,hD,hd,h'⟩ := hs E he
    apply h' (hc.2.2 D (hD.trans (up (hb E he).2 _)) _ _)
    · refine Disjoint.mono_left hD (miss_iff.mpr ?_)
      exact disjoint_left.mpr fun v hv hk =>
        hA {v} (mem_union_left _ (mem_image_of_mem (fun v => ({v} : Finset V)) hk))
          (singleton_subset_iff.mpr (hh hv))
    · intro F hf hf'
      have hF : Set.InjOn Prod.fst (↑F : Set (V × Fin m)) := hd.mono hf'
      have hm : downstairs F ∈ extract J₀ :=
        mem_image_of_mem _ (mem_filter.mpr ⟨hf,hF⟩)
      exact hA _ (mem_union_right B hm) ((below.mp (hf'.trans hD)).trans hh)
  obtain ⟨G,hg,hw⟩ := semantic_cover hb h₂ hq h₃
  exact ⟨G,hg,hw.trans h₁⟩

theorem charge (hb : Based H W) (hq : 0 ≤ q) (hs : Simple H L)
    (hc : CardOK L O (sheet m W) K J₀) (ht : 0 ≤ t) (hy : Heavy q y H) :
    Real.exp (-(4*(m:ℝ)^2*q*t*(downstairs K).card)) ≤
    Real.exp (-(2*(m:ℝ)^2*t*y)) * tag q (m:ℝ) t K J₀ := by
  obtain ⟨G,hg,hw⟩ := descend hb hq hs hc
  have h₁ := mul_le_mul_of_nonneg_left ((hy G hg).trans hw)
    (show 0 ≤ 2*(m:ℝ)^2*t by positivity)
  have h₂ : (K.card:ℝ) ≤ ((downstairs K).card:ℝ)*m := by exact_mod_cast row_size K
  rw [tag,←Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*(m:ℝ)*q*t by positivity)]

end
end Flagship.Containers.Routing.Reused
