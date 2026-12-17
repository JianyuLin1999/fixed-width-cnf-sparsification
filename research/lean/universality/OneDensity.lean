import FamilySize

/-!
# The first-round scale for maximum one-density
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

def factor (α : ℝ) (n : ℕ) : ℝ := (n:ℝ)^α
def strength (ρ α : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-1/ρ + 8*α)

theorem split_strength (hn : 0 < n) (ρ α : ℝ) :
    strength ρ α n = (n:ℝ)^(-1/ρ) * (factor α n)^8 := by
  unfold strength factor
  rw [Real.rpow_add (by positivity),
    show 8*α = α*((8:ℕ):ℝ) by norm_num;ring, Real.rpow_mul_natCast (by positivity)]

theorem one_sufficient {H : Host n} (hn : 0 < n) (hρ : 0 < ρ)
    (hh : One H ρ) (α : ℝ) :
    Sufficient H (factor α n) (strength ρ α n) := by
  intro F hf hF
  have h := hh F hf hF
  have hm : 1 ≤ ((vertices F).card:ℝ)+(-1/ρ)*(F.card:ℝ) := by
    field_simp
    linarith
  have ha := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn) hm
  rw [Real.rpow_one,Real.rpow_add (by positivity),Real.rpow_natCast,
    Real.rpow_mul_natCast (by positivity)] at ha
  rw [split_strength hn,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (by unfold factor; positivity)

theorem defect_mono {P Q : Host n → Prop} (h : ∀ H, P H → Q H)
    (Δ : ℕ) (q y : ℝ) (G : Host n) :
    defect (family n Δ P) copies q y G ≤ defect (family n Δ Q) copies q y G := by
  have he : ready (family n Δ Q) copies q y G → ready (family n Δ P) copies q y G := by
    intro h' H hh
    obtain ⟨hm,hd,hP⟩ := mem_filter.mp hh
    exact h' H (mem_filter.mpr ⟨hm,hd,h H hP⟩)
  unfold defect
  split
  · split <;> norm_num
  next hn => rw [if_neg (mt he hn)]

end
end Flagship.Containers.Routing.Universality
