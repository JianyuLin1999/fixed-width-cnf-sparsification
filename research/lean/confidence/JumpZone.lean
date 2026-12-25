import JumpStable

/-!
# A uniform range for the first noninteger transition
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
theorem theta_one (m : ℕ) : 1 ≤ theta m := by
  unfold theta
  exact le_add_of_nonneg_right (by positivity)

structure Zone (m : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/10000
  sum : ((m:ℝ)+2)*δ ≤ 1/10000
  shapeTable : ∀ u, Relaxed (m+1) (theta m) (10*δ) (m+2) u → Fan m u column
  exclude : ∀ u, ¬ Relaxed (m+1) (theta m) (10*δ) (m+3) u

theorem zone (hm : 2 ≤ m) : ∃ δ, Zone m δ := by
  obtain ⟨a,ha,_,hf⟩ := persistent_fan hm
  obtain ⟨b,hb,_,hg⟩ := gap (m+1) (m+3) (theta m) (no_second hm)
  let δ := min (1/10000/((m:ℝ)+2)) (min a b / 10)
  have h₀ : δ ≤ min a b / 10 := min_le_right _ _
  have h₁ : ((m:ℝ)+2)*δ ≤ 1/10000 := (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
  have hδ : 0 < δ := by unfold δ; positivity
  exact ⟨δ,hδ,by nlinarith [Nat.cast_nonneg (α:=ℝ) m],h₁,
    fun u h => hf u (h.shift le_rfl (by linarith [min_le_left a b])),
    fun u h => hg u (h.shift le_rfl (by linarith [min_le_right a b]))⟩

theorem Zone.excludes (hd : Zone m δ) (hw : ∀ v, 0 < w v)
    (hr : ranked H W (m+1)) (hc : Costly H w T) (hl : theta m - δ ≤ T) (hu : T ≤ theta m) :
    ¬ Pack H W w T δ (m+3) := by
  intro h
  obtain ⟨u,h₁⟩ := approximate hw hr hc (by linarith [hd.small,theta_one m]) (by linarith [hd.small,theta_one m]) h
  exact hd.exclude u (h₁.shift hu (by linarith [hd.pos]))

theorem Zone.shape (hd : Zone m δ) (hw : ∀ v, 0 < w v)
    (hr : ranked H W (m+1)) (hc : Costly H w T) (hl : theta m - 3*δ ≤ T) (hu : T ≤ theta m)
    {f : Fin (m+2) → Finset V} (hf : ∀ i, Near H W w T (4*δ) (f i))
    (hs : ∀ i j, i ≠ j → 1/4 ≤ mass w (f i \ f j)) : Fan m w f := by
  have h₁ := relaxed_table hw hr hc (by linarith [hd.small,theta_one m]) (by linarith [hd.small,theta_one m]) hf hs
  exact table_fan (hd.shapeTable _ (h₁.shift hu (by linarith [hd.pos])))

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
