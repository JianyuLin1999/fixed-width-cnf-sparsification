import LiftFieldMesh
import LiftCurve
import PacketOutput

/-!
# An explicit obstruction for projected signed covers with arbitrary witnesses
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

open Binary.Lift

def FieldCurve (K l : ℕ) (x α ε : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], l^19 < p → p ≤ 2*l^19 →
    ∀ (γ : ZMod p) (e : Fin ((l^19)^(K+1)) → Point p K)
      (f : Fin (p^degreeCount K) → Vec p (degreeCount K)),
    IsPrimitiveRoot γ (p-1) → Injective e → Injective f →
      ∀ m, Curve (input m (explicitAlphabet (l^9) γ e f))
        (law m (explicitAlphabet (l^9) γ e f) (pow_pos (Fact.out : p.Prime).pos _))
        ε x α (ε^(α/256)) ((1+α/8)*ε)

theorem ScalePoint.uniform (hs : ScalePoint l x α ε) (hx : 0 < x) (hx' : x ≤ 1)
    (ha : 0 < α) (hu : α < 1) : FieldCurve (dimension α) l x α ε := by
  intro p inst hp hp' γ e f hg he hf
  have hk := (dimension_bounds ha hu).1
  have h₀ := hs.field.large
  have hl : 0 < l := by omega
  have hδ : (α/2)^2 < 1 := by nlinarith
  have hy := hs.field.prices hk (by positivity) hδ hp.le hp' hg he hf
  have he' := hs.rate
  have hc := folded_price ha hu hl he' hs.small hs.floor
  have hz : 0 < scale ε :=
    pos_of_mul_pos_right (lt_trans (show 0 < ε⁻¹ by positivity)
      (hs.floor.trans_lt hs.upper)) (mul_nonneg hx.le (by linarith))
  apply hy.curve hx hx' ha hu hz hc _ (hs.gap hx ha hu hp.le)
  push_cast
  rw [← pow_mul]
  exact hs.lower

/-- The field interval, direction count and all grid sizes are functions of l.
No search for a set system with probabilistic properties is required. -/
theorem field_curve (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ l, ScalePoint l x α ε ∧ FieldCurve (dimension α) l x α ε := by
  filter_upwards [scale_fields hx ha hu] with ε he
  obtain ⟨l,hl⟩ := he
  exact ⟨l,hl,hl.uniform hx hx' ha hu⟩

theorem FieldCurve.choose (hc : FieldCurve K l x α ε) (hl : 0 < l) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, l^19 < p ∧ p ≤ 2*l^19 ∧
      ∃ (Y : Alphabet ((l^19)^(K+1)) (p^degreeCount K)) (hp : 0 < p^degreeCount K),
      ∀ m, Curve (input m Y) (law m Y hp) ε x α (ε^(α/256)) ((1+α/8)*ε) := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (l^19) (by positivity)
  let inst : Fact p.Prime := ⟨hp⟩
  obtain ⟨γ,hg⟩ := generator p
  have h₃ : Fintype.card (Fin ((l^19)^(K+1))) ≤ Fintype.card (Point p K) := by
    rw [Fintype.card_fin,vec_card]
    exact Nat.pow_le_pow_left h₁.le _
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le h₃
  let f := (Fintype.equivFinOfCardEq (vec_card p (degreeCount K))).symm
  exact ⟨p,inst,h₁,h₂,explicitAlphabet (l^9) γ e f,pow_pos hp.pos _,
    hc p h₁ h₂ γ e f hg e.injective f.injective⟩

end
end Flagship.Folded
