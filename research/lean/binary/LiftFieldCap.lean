import LiftExplicit
import LiftProfile

/-!
# The observed profile at the enlarged bit cap for every field choice
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

open Binary.Lift

def FieldTest (K l : ℕ) (x α ε β : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], l^19 < p → p ≤ 2*l^19 →
    ∀ (γ : ZMod p) (e : Fin ((l^19)^(K+1)) → Point p K)
      (f : Fin (p^degreeCount K) → Vec p (degreeCount K)),
    IsPrimitiveRoot γ (p-1) → Injective e → Injective f →
      Against (explicitAlphabet (l^9) γ e f) (pow_pos (Fact.out : p.Prime).pos _) ε β x α

theorem explicit_projected (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ l, ScalePoint l x α ε ∧
      ∀ β : ℝ, β ≤ ε^(1-α/512) → FieldTest (dimension α) l x α ε β := by
  filter_upwards [field_curve hx hx' ha hu,saving ha] with ε he hs
  obtain ⟨l,hl,hc⟩ := he
  have h₀ := hl.field.large
  have hL : 0 < l := by omega
  refine ⟨l,hl,?_⟩
  intro β hb p inst hp hp' γ e f hg he hf
  exact against (by positivity) hl.rate (hs β hb) (hc p hp hp' γ e f hg he hf)

theorem field_subpower {β : ℝ → ℝ} (hb : Subpower β)
    (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ l, ScalePoint l x α ε ∧
      FieldTest (dimension α) l x α ε (β ε) := by
  filter_upwards [explicit_projected hx hx' ha hu,hb.2 (α/512) (by positivity)] with ε he hs
  obtain ⟨l,hl,hc⟩ := he
  exact ⟨l,hl,hc _ hs⟩

end
end Flagship.Folded
