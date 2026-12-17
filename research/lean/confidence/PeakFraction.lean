import PeakUniform

/-!
# Product certificates including the empty test for the lower examples
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

def Cert (H : Graph V) (W : Finset V) (w : V → ℝ) (T : ℝ) : Prop :=
  ∀ (f : Finset V → ℝ), (∀ F, 0 ≤ f F) → ∀ a : ℝ, 0 ≤ a →
    (∀ E ∈ H, a ≤ ∑ F ∈ E.powerset, f F) →
      T*a ≤ ∑ F ∈ W.powerset, (∏ v ∈ F, w v)*f F

theorem affordable (hr : ranked H W r) (hc : Cert H W w T)
    (hg : Covers G H) : T ≤ Fragments.price w G := by
  let f (F : Finset V) := if F ∈ G then (1:ℝ) else 0
  have hf (F) : 0 ≤ f F := by unfold f;split <;> norm_num
  have hm (E) (he : E ∈ H) : 1 ≤ ∑ F ∈ E.powerset, f F := by
    obtain ⟨F,hF,hFe⟩ := hg.1 E he
    have hh := single_le_sum (f:=f) (fun F _ => hf F) (mem_powerset.mpr hFe)
    simpa only [f,if_pos hF] using hh
  have hs : W.powerset.filter (· ∈ G) = G := by
    ext F
    rw [mem_filter,mem_powerset,and_iff_right_iff_imp]
    intro hF
    obtain ⟨E,he,hs⟩ := (hg.2 F hF).2
    exact hs.trans (hr E he).2.1
  have hh := hc f hf 1 zero_le_one hm
  simp only [mul_one,f,mul_ite,mul_zero,←sum_filter,hs] at hh
  exact hh

theorem sites_cert (hw : ∀ v, 0 < w v) (hT : 0 ≤ T) (hu : T ≤ 1)
    (hs : T ≤ ∑ v ∈ S, w v) : Cert (singles S) S w T := by
  intro f hf a _ ha
  let g (F : Finset V) := (∏ v ∈ F, w v)*f F
  have hh : T*a ≤ f ∅ + ∑ v ∈ S, w v * f {v} := by
    rcases le_total a (f ∅) with h|h
    · exact (mul_le_mul_of_nonneg_left h hT).trans
        ((mul_le_of_le_one_left (hf _) hu).trans
          (le_add_of_nonneg_right (sum_nonneg fun v _ => mul_nonneg (hw v).le (hf _))))
    have he (v) (hv : v ∈ S) : a-f ∅ ≤ f {v} := by
      have hi := ha _ (mem_image_of_mem (fun v => ({v}:Finset V)) hv)
      rw [←insert_empty_eq,sum_powerset_insert (notMem_empty _)] at hi
      simpa using (show a ≤ f ∅ + f {v} by simpa using hi) |> fun h' => by linarith
    have hi := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)
    rw [sum_mul] at hi
    have hj := hi.trans (sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (he v hv) (hw v).le))
    linarith [mul_le_of_le_one_left (hf ∅) hu]
  have h₀ : (∅ : Finset V) ∉ singles S := by simp [singles]
  have hs' : insert ∅ (singles S) ⊆ S.powerset := by
    intro F hF
    rcases mem_insert.mp hF with rfl|hF
    · simp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hF
    exact mem_powerset.mpr (singleton_subset_iff.mpr hv)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=g) hs'
    (fun F _ _ => mul_nonneg (prod_nonneg fun v _ => (hw v).le) (hf _)))
  rw [sum_insert h₀,singles,sum_image (singleton_injective.injOn)]
  simpa [g] using hh

end
end Flagship.Containers.Routing.Precision
