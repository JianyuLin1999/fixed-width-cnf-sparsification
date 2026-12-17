import PivotGrid
import PivotEligible

/-!
# The error budget for a repaired sample
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


def budget (b d : ℕ) : ℝ := (256*(b:ℝ)*d*d)⁻¹

theorem budget_pos (hb : 0 < b) (hd : 0 < d) : 0 < budget b d := by
  unfold budget
  positivity

theorem budget_le (hb : 0 < b) (hd : 0 < d) (ht : total m Δ L ≤ budget b d * m) :
    total m Δ L ≤ m / 32 ∧ 8*b*d*d*(heavy m Δ L).card ≤ m := by
  have hp : (0:ℝ) < 256*(b:ℝ)*d*d := by positivity
  rw [budget,le_inv_mul_iff₀ hp] at ht
  have hl : (32:ℝ) ≤ 256*(b:ℝ)*d*d := by
    have hu : (1:ℝ) ≤ (b:ℝ)*d*d := by exact_mod_cast (show 1 ≤ b*d*d by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    linarith
  have hn : 0 ≤ total m Δ L := sum_nonneg fun _ _ => price_nn ..
  refine ⟨?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hl hn]
  have hg := mul_le_mul_of_nonneg_left (heavy_le m Δ L) (by positivity : (0:ℝ) ≤ 8*(b:ℝ)*d*d)
  have h : 8*(b:ℝ)*d*d*(heavy m Δ L).card ≤ m := by linarith
  exact_mod_cast h

theorem sample_repair (hn : 0 < n) (hd : 0 < d) (hb : 0 < b)
    (hm : m + t*d = n) (hm' : 2*m ≤ n) (ha : abundant G d (n%d))
    (hu : available G d U) (hs : fits d b m U.card)
    (ht : total m Δ L ≤ budget b d * m) :
    ∃ W, available G d W ∧ W.card = m ∧ Disjoint W (heavy m Δ L) ∧
      b * (W \ U).card ≤ 3*m := by
  obtain ⟨M,hM,rfl⟩ := hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := repair_sizes hd hb hm hm' hs (budget_le hb hd ht).2 hn
  obtain ⟨N,hN,hN'⟩ := abundant_avoid ha (Nat.mod_le ..) h₃
  obtain ⟨W,hW,hc,hw,hl⟩ := repair_packing hd hm hM hN hN' h₁ h₂
  exact ⟨W,hW,hc,hw,(Nat.mul_le_mul_left b (by omega)).trans h₄⟩

end
end Flagship.Containers.Routing.Universality.Pivot
