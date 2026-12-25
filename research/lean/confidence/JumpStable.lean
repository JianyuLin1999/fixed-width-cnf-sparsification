import JumpFan

/-!
# The center survives compression and small price changes
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
theorem fitted_fan (hm : 2 ≤ m) {u : Row (m+2) → ℝ} (h : Fits (m+1) (theta m) (m+2) u) : Fan m u column := by
  obtain ⟨hw,hf,hs,hc⟩ := h
  let S := support univ u
  have hp (i : Fin (m+2)) : Pure (induced (model (m+1) (m+2)) S) S (pad u) (theta m) (column i ∩ S) :=
    trim hw ⟨subset_univ _,hf i,column_hits (m+1) i⟩
  have h₀ := fan_exact hm (pad_pos u) (Half.rank_inside (model_rank (m+1) (m+2)) _)
    (remove_zero hw (model_rank (m+1) (m+2)).base hc) (trimmed_injective hw hs) hp
  apply h₀.transfer
  · intro i j
    change mass (pad u) ((column i ∩ S) \ (column j ∩ S)) = _
    rw [show (column i ∩ S) \ (column j ∩ S) = (column i \ column j) ∩ S by
      ext; simp; tauto]
    exact support_mass hw (subset_univ _)
  intro i j k
  have he : ((column i ∩ S) \ (column k ∩ S)) ∩ ((column j ∩ S) \ (column k ∩ S)) =
      ((column i \ column k) ∩ (column j \ column k)) ∩ S := by ext; simp; tauto
  rw [he]
  exact support_mass hw (subset_univ _)

theorem table_fan {f : Fin (m+2) → Finset V} (h : Fan m (table f w) column) : Fan m w f := by
  apply h.transfer
  · exact gap_sum f w
  intro i j k
  unfold mass
  rw [mass_sum]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp [column,pattern]
  exact fun hv _ _ _ => active_in f i hv


theorem persistent_fan (hm : 2 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧
      ∀ w, Relaxed (m+1) (theta m) δ (m+2) w → Fan m w column :=
  stable (m+1) (m+2) (theta m) _ fun _ _ ht h => (fitted_fan hm h).eventually ht

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
