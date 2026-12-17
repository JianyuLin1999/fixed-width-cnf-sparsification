import ProbeConditions
import FiniteWeights

/-!
# Reverse sampling with an arbitrary nonnegative input weight

The rectangle can be fixed using the probe string alone. Only one
small-set tail bound is charged per string.
-/
namespace Robust
open Finset Typical
open scoped Classical
noncomputable section
variable {X L R : Type} [Fintype L] [Fintype R]
  {u : Test} {b κ : ℝ} {I : Finset (Matrix L R)} {μ : Matrix L R → ℝ}

def Spans (H : Matrix L R) (ρ b : ℝ) : Prop :=
  ∀ U V, thin (4*ρ) U → thin (4*ρ) V → b ≤ (remain H U V).card

def Tail (μ : Matrix L R → ℝ) (J b κ : ℝ) : Prop :=
  ∀ D : Matrix L R, (D.card:ℝ) ≤ J →
    mass μ (univ.filter fun H => b ≤ ((H ∩ D).card:ℝ)) ≤ κ

theorem signal_mass (hμ : ∀ H, 0 ≤ μ H) (ht : Tail μ (2*u.J) b κ) (hk : 0 ≤ κ)
    (hi : ∀ H ∈ I, Spans H u.ρ b) (f : X → Matrix L R) (y : Fin u.v → X) :
    mass μ (I.filter fun H => signal u f H y) ≤ κ := by
  by_cases hs : Sparse (unseen f y) u.ρ (2*u.J)
  · obtain ⟨U,V,hu,hv,hr⟩ := hs
    refine (mass_mono hμ ?_).trans (ht _ hr.le)
    intro H hH
    obtain ⟨hH,hg,_⟩ := mem_filter.mp hH
    refine mem_filter.mpr ⟨mem_univ _,(hi H hH U V hu hv).trans
      (Nat.cast_le.mpr (card_le_card ?_))⟩
    intro e he
    obtain ⟨he,ha,hb⟩ := mem_remain.mp he
    exact mem_inter.mpr ⟨he,mem_remain.mpr ⟨hg he,ha,hb⟩⟩
  have he : (I.filter fun H => signal u f H y) = ∅ := by
    exact eq_empty_of_forall_notMem fun _ hm => hs (mem_filter.mp hm).2.2
  rwa [he,mass_empty]

theorem single [Nonempty L] (A : X → Finset L) (Z : X → Finset R)
    (S : Matrix L R → Finset X) (W : Finset X)
    (hu : Valid u L R) (hμ : ∀ H, 0 ≤ μ H) (ht : Tail μ (2*u.J) b κ) (hk : 0 ≤ κ)
    (hi : ∀ H ∈ I, Spans H u.ρ b)
    (hs : ∀ H ∈ I, safe (incid A Z) H (S H))
    (hh : ∀ H ∈ I, Spread A Z (S H) u.ρ u.η u.β)
    (hw : ∀ H ∈ I, strong u (S H) W) :
    u.π^u.v * mass μ I ≤ 2*κ := by
  by_cases he : I.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he,mass_empty,mul_zero]
    positivity
  obtain ⟨H,hH⟩ := he
  have hw' : 0 < W.card := by
    by_contra! hw'
    have hem := card_eq_zero.mp (Nat.eq_zero_of_le_zero hw')
    have h := (hw H hH).2
    simp [hem] at h
  let f := incid A Z
  let Q := probes u.v W
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos (α:=ℝ) |>.mpr hw') u.v)
  calc
    _ = ∑ H ∈ I, μ H * (u.π^u.v * (W.card:ℝ)^u.v) := by rw [← sum_mul,mass]; ring
    _ ≤ ∑ H ∈ I, μ H * (2*((Q.filter (signal u f H)).card:ℝ)) :=
      sum_le_sum fun H hi' => mul_le_mul_of_nonneg_left
        (signal_count A Z hu (hs H hi') (hh H hi') (hw H hi')) (hμ H)
    _ = 2 * ∑ H ∈ I, μ H * ((Q.filter (signal u f H)).card:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 2 * ∑ y ∈ Q, mass μ (I.filter fun H => signal u f H y) := by rw [weighted_swap]
    _ ≤ 2 * ∑ _y ∈ Q, κ := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => signal_mass hμ ht hk hi f y) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul,show Q=probes u.v W from rfl,card_probes,Nat.cast_pow]; ring

end
end Robust
