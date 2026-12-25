import SpectrumCopies

/-!
# Rounding all vertex weights from above on one finite grid
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Half Filter Topology

def grid (w : V → ℝ) (q : ℝ) (v : V) := q * ⌈w v / q⌉₊

omit [DecidableEq V] in
theorem grid_bounds (hw : ∀ v, 0 ≤ w v) (hq : 0 < q) (v : V) :
    w v ≤ grid w q v ∧ grid w q v ≤ w v + q := by
  unfold grid
  constructor
  · exact (div_le_iff₀' hq).mp (Nat.le_ceil _)
  have h := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (div_nonneg (hw v) hq.le)).le hq.le
  rwa [mul_add,mul_div_cancel₀ _ hq.ne',mul_one] at h

omit [DecidableEq V] in
theorem grid_tends (hw : ∀ v, 0 ≤ w v) :
    Tendsto (grid w) (𝓝[>] 0) (𝓝 w) := by
  refine tendsto_pi_nhds.mpr fun v => ?_
  have hu : Tendsto (fun q : ℝ => w v + q) (𝓝[>] 0) (𝓝 (w v)) := by
    simpa using tendsto_const_nhds (x:=w v) |>.add
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id (s:=Set.Ioi (0:ℝ)) (a:=0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq using (grid_bounds hw hq v).1
  filter_upwards [self_mem_nhdsWithin] with q hq using (grid_bounds hw hq v).2

theorem realize_grid [Fintype V] (w : V → ℝ) (q : ℝ) :
    ∃ m, 0 < m ∧ ∃ Z : Finset (V × Fin m), quote q Z = grid w q := by
  let c (v : V) := ⌈w v / q⌉₊
  let m := (∑ v, c v)+1
  let Z := univ.filter fun a : V × Fin m => a.2.val < c a.1
  refine ⟨m,Nat.succ_pos _,Z,?_⟩
  funext v
  have he : (fibre Z v).image Fin.val = range (c v) := by
    ext i
    simp only [mem_range,mem_image,fibre,mem_filter,Z,mem_univ,true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩; exact ha
    intro hi
    have hm : c v ≤ ∑ x, c x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
    exact ⟨⟨i,lt_of_lt_of_le hi (le_trans hm (Nat.le_succ _))⟩,hi,rfl⟩
  have hn := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective,card_range] at hn
  rw [quote,hn]
  rfl

omit [DecidableEq V] in
theorem continuous_survive (H : Graph V) (W : Finset V) (t : ℝ) :
    Continuous (fun u => survive H W u t) := by
  unfold survive mean Profile.line odds
  fun_prop

end
end Flagship.Containers.Routing.Precision.Spectrum
