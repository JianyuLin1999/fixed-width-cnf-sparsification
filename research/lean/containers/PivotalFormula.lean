import PivotalComplete

/-!
# Two finite polynomials for the complete uniform test
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

def denom (n r : ℕ) (w : ℝ) :=
  ∑ i ∈ range r, (n.choose i:ℝ) * w^i

omit [DecidableEq V] in
theorem legal_mass (hr : r ≤ W.card) (w : ℝ) :
    op W w (okay (powersetCard r W)) = denom W.card r w := by
  unfold op
  have h : ∀ Z ∈ W.powerset, w^Z.card * okay (powersetCard r W) Z =
      (fun i => if i < r then w^i else (0:ℝ)) Z.card := by
    intro Z hz
    simp [okay,legal_card (r:=r) (mem_powerset.mp hz)]
  rw [sum_congr rfl h,sum_powerset_apply_card (fun i => if i < r then w^i else 0)]
  have he : (range (W.card+1)).filter (· < r) = range r := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [nsmul_eq_mul,mul_ite,mul_zero,←sum_filter,he,denom]

theorem total_pos (hr : 0 < r) (hw : 0 < w) (W : Finset V) (q : ℝ) :
    op W w (fun X => okay (powersetCard r W) X * bill q (live (powersetCard r W) X)) =
      (W.card.choose r:ℝ)*((w+q)^r-w^r) := by
  have h := transport (H:=powersetCard r W) (W:=W) (fun E he =>
    ⟨(full_rank W hr E he).1,(full_rank W hr E he).2.1⟩) w (fun F => (q/w)^F.card)
  simp only [←mul_pow,mul_div_cancel₀ _ hw.ne',power_sum] at h
  simp only [bill_sum]
  rw [h,op]
  have hu (Z : Finset V) (hz : Z ∈ W.powerset) :
      w^Z.card * ((1+q/w)^(core (powersetCard r W) Z).card - 1) =
        if Z.card = r then (w+q)^r-w^r else 0 := by
    by_cases ht : Z.card = r
    · rw [core_complete (mem_powerset.mp hz) ht,if_pos ht,ht,mul_sub,←mul_pow,
        mul_one,mul_add,mul_one,mul_div_cancel₀ _ hw.ne']
    simp [core_empty (mem_powerset.mp hz) ht,ht]
  have he : W.powerset.filter (fun Z => Z.card = r) = powersetCard r W := by
    ext Z
    simp
  rw [sum_congr rfl hu,←sum_filter,he,sum_const,card_powersetCard,nsmul_eq_mul]

theorem full_formula (hr : 0 < r) (hR : r ≤ W.card) (hw : 0 ≤ w) (q : ℝ) :
    avg (powersetCard r W) W q w =
      (W.card.choose r:ℝ) * ((w+q)^r-w^r) / denom W.card r w := by
  have hh : Set.EqOn (fun b => op W b
      (fun X => okay (powersetCard r W) X * bill q (live (powersetCard r W) X)))
      (fun b => (W.card.choose r:ℝ)*((b+q)^r-b^r)) (Set.Ioi 0) :=
    fun _ h => total_pos hr h W q
  rw [avg,legal_mass hR]
  exact congrArg (fun u => u / denom W.card r w) (hh.closure
    (by unfold op; fun_prop) (by fun_prop) (show w ∈ closure (Set.Ioi 0) by
      rw [closure_Ioi];exact hw))

end Pivotal

end
end Flagship.Containers.Routing
