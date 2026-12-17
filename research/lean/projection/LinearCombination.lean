import SignedMass
import ExplicitUnions

/-!
# Cancellation costs, even under different per-piece budgets
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section

variable {I V : Type} [DecidableEq V]
    {J : Finset I} {A : I → Finset V} {S : Finset V} {τ π δ : ℝ}

theorem signed_sum {a p : I → ℝ} (hp : ∀ i ∈ J, 0 ≤ p i)
    (h : ∀ i ∈ J, Inaccurate (a i) (p i) S (A i)) (ha : ∀ i ∈ J, 0 ≤ a i)
    (c : I → ℝ) (hd : deficit S (linear J A c) ≤ δ*S.card) :
    (1-δ-2*∑ i ∈ J, a i)*S.card ≤ 2*∑ i ∈ J, p i * (|c i| * (A i).card) := by
  obtain ⟨R,hr,he,hh⟩ := remove_small hp h ha
  have hb := linear_upper J A c _ R hh
  have hu := deficit_lower (linear J A c) hr
  have hx : (∑ i ∈ J, |c i| * (2*p i*(A i).card)) =
      2*∑ i ∈ J, p i * (|c i| * (A i).card) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hx] at hb
  linarith only [he,hb,hu,hd]

theorem signed_expenditure (ht : 0 ≤ τ) (hp : 0 ≤ π)
    (h : ∀ i ∈ J, Inaccurate τ π S (A i)) (c : I → ℝ)
    (hd : deficit S (linear J A c) ≤ δ*S.card) :
    (1-δ-2*J.card*τ)*S.card ≤ 2*π*expenditure J A c := by
  have hh := signed_sum (fun _ _ => hp) h (fun _ _ => ht) c hd
  rwa [sum_const,nsmul_eq_mul,← mul_sum,← mul_assoc,← mul_assoc] at hh

namespace Explicit
open Flagship.Projected Typical
variable {n k : ℕ} {H : Graph n k} {b s : ℝ}

theorem HardHost.signed (h : HardHost H s b τ π)
    (J : Finset I) (F : I → CNF (Fin n))
    (hc : ∀ i ∈ J, ((supports (F i)).card:ℝ) ≤ expense k n s b)
    (c : I → ℝ)
    (hd : deficit (Typical.solutions (edges n k) H)
        (linear J (fun i => models (F i)) c) ≤
      δ*(Typical.solutions (edges n k) H).card) :
    (1-δ-2*J.card*τ)*(Typical.solutions (edges n k) H).card ≤
      2*π*expenditure J (fun i => models (F i)) c := by
  obtain ⟨hp,hπ,_⟩ := h.rates
  exact signed_expenditure (hp.le.trans hπ) hp.le
    (fun i hi => h.lower _ ⟨_,controlled (F i),hc i hi⟩) c hd

end Explicit
end
end Robust
