import LogRankStep

/-!
# A logarithmic price bound at arbitrary total cost
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def scale (r : ℕ) : ℝ := 2^(58:ℕ) * max 1 (Nat.clog 2 r : ℝ)

theorem scale_pos (r : ℕ) : 0 < scale r := by unfold scale; positivity

theorem span_start (hq : 0 < q) (hl : scale r*q ≤ P) :
    Span P P q (Nat.clog 2 r) := by
  have hh := mul_le_mul_of_nonneg_right
    (le_max_right (1:ℝ) (Nat.clog 2 r : ℝ)) hq.le
  unfold scale at hl
  unfold Span draw
  linarith

def independent (H : Graph V) (W : Finset V) := W.powerset.filter (Legal H)

theorem independent_ideal (hb : Based H W) : IdealOn W (independent H W) := by
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩,
    fun _ hx => mem_powerset.mp (mem_filter.mp hx).1,?_⟩
  · exact fun E he hm => (hb _ he).1.ne_empty (subset_empty.mp hm)
  intro X Y hy hx
  obtain ⟨hw,hl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_powerset.mpr (hy.trans (mem_powerset.mp hw)),hl.mono hy⟩

variable [DecidableEq V]

theorem independent_mass (H : Graph V) (W : Finset V) (p : ℝ) :
    mass W p (independent H W) = coin W p (okay H) := by
  change _ = avg W p (okay H)
  refine avg_congr (fun X hx => ?_) p
  simp [mark,independent,okay,hx]

theorem price (hr : ranked H W r) (hq : 0 < q) (hl : scale r*q ≤ P) (hp : P < 1)
    (hx : Heavy q x H) :
    P * x ≤ 3*q * (-log (coin W P (okay H))) := by
  have h₀ := (mul_pos (scale_pos r) hq).trans_le hl
  have ht : Room P P := ⟨h₀,hp,by linarith,le_rfl⟩
  obtain ⟨hu,he⟩ := initial_trial ht (independent_ideal hr.base)
  have hg : ranked H W (2^Nat.clog 2 r) := fun E hm =>
    ⟨(hr E hm).1,(hr E hm).2.1,(hr E hm).2.2.trans (Nat.le_pow_clog (by norm_num) _)⟩
  have hh := rank_power W P hq _ hu (span_start hq hl) hg (fun _ h => (mem_filter.mp h).2) hx
  rw [independent_mass] at he
  refine hh.trans (mul_le_mul ?_ he hu.nn (by positivity))
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_right (allowance_le _) hq.le

end
end Flagship.Containers.Routing.Erasure
