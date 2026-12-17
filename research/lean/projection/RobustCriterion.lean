import EnergySpread
import EnergySelection

/-!
# A distribution-free local criterion for a robust dictionary lower bound

There are two independent local systems. Each label incidence excludes
the product of its two activation events. The assumptions involve only
local systems before sampling and scalar inequalities.
-/
namespace Robust
open Finset Typical
open scoped Classical
noncomputable section
variable {X Y L R : Type} [Fintype L] [Fintype R]
  {P : Side X L} {Q : Side Y R} {q m a b r s t : ℝ} {u : Test}

structure Local (P : Side X L) (Q : Side Y R) (q m a b : ℝ) (u : Test) : Prop where
  positive : 0 < a
  nonneg : 0 ≤ b
  low : 128*a^7*b ≤ u.β^2
  left : P.Regular q m a
  right : Q.Regular q m a
  hits : P.Covers q m b u.ρ u.η
  hits' : Q.Covers q m b u.ρ u.η

def selected (P : Side X L) (Q : Side Y R) (q m a r : ℝ) (u : Test) :=
  univ.filter fun H => target P Q q m / 2 ≤ countPairs P Q H ∧
    both P Q q m H ≤ 32*a^7*target P Q q m ^2 ∧ Spans H u.ρ r

theorem selected_mass (h : Local P Q q m a b u) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hf : Real.exp (failRate L R u.ρ r q s) ≤ 1/(16*a^4)) :
    1/(8*a^4) ≤ mass (source q) (selected P Q q m a r u) := by
  have ht := target_pos h.left.toBase h.right.toBase q
  exact select_mass (source_nn hq) ht h.positive (total q) (countPairs P Q) (both P Q q m)
    (fun H => Spans H u.ρ r) (count_mean h.left.toBase h.right.toBase hq)
    (count_second h.left h.right hq h.positive.le) (fun _ _ => both_nn _ _ _ _ _)
    (both_mean h.left h.right hq h.positive.le) ((spans_failure L R hq hs _ _).trans hf)

theorem selected_spread (h : Local P Q q m a b u) (hb : 0 ≤ u.β)
    (H : Matrix L R) (he : H ∈ selected P Q q m a r u) :
    Spread (leftLabels P) (rightLabels Q) (pairs P Q H) u.ρ u.η u.β :=
  energy_spread h.left.toBase h.right.toBase h.hits h.hits' h.nonneg hb h.low
    (mem_filter.mp he).2.1 (mem_filter.mp he).2.2.1

theorem selected_positive (h : Local P Q q m a b u)
    (H : Matrix L R) (he : H ∈ selected P Q q m a r u) : (pairs P Q H).Nonempty := by
  have h₀ := target_pos h.left.toBase h.right.toBase q
  exact card_pos.mp (Nat.cast_pos.mp
    ((by positivity : 0 < target P Q q m / 2).trans_le (mem_filter.mp he).2.1))

variable [Nonempty L]

theorem criterion (h : Local P Q q m a b u) (hu : Valid u L R)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : Real.exp (failRate L R u.ρ r q s) ≤ 1/(16*a^4))
    (D : Finset (Finset (X × Y)))
    (gap : D.card * (2 * Real.exp (q*Real.exp t*(2*u.J) - t*r)) <
      u.π^u.v * (1/(8*a^4))) :
    ∃ H : Matrix L R, (pairs P Q H).Nonempty ∧ Spans H u.ρ r ∧
      ∀ W ∈ D, ¬strong u (pairs P Q H) W := by
  have hh := selected_mass h hq hs hf
  obtain ⟨H,he,hh'⟩ := avoid (leftLabels P) (rightLabels Q) (pairs P Q) D hu
    (source_nn hq) (small_tail L R hq ht (2*u.J) r) (Real.exp_pos _).le
    (I:=selected P Q q m a r u) (fun _ he => (mem_filter.mp he).2.2.2)
    (fun _ _ => safe_pairs _ _ _) (selected_spread h hu.β)
    (gap.trans_le (mul_le_mul_of_nonneg_left hh (pow_nonneg hu.π.le _)))
  exact ⟨H,selected_positive h H he,(mem_filter.mp he).2.2.2,hh'⟩

theorem obstruction (h : Local P Q q m a b u) (hu : Valid u L R)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : Real.exp (failRate L R u.ρ r q s) ≤ 1/(16*a^4))
    (D : Finset (Finset (X × Y)))
    (gap : D.card * (2 * Real.exp (q*Real.exp t*(2*u.J) - t*r)) <
      u.π^u.v * (1/(8*a^4))) :
    ∃ H : Matrix L R, (pairs P Q H).Nonempty ∧ ∀ (M : ℕ) (δ : ℝ),
      2*M*u.τ < 1-δ → 2*M*u.π ≤ 1 → ¬represents D M δ (pairs P Q H) := by
  obtain ⟨H,hp,_,hh⟩ := criterion h hu hq hs ht hf D gap
  exact ⟨H,hp,fun _ _ => impossible hu.τ hu.π.le hp (fun W hw => weak hu.τ hu.π.le (hh W hw))⟩

end
end Robust
