import HullPrice

/-!
# Integrating the sharp slope bound along a curve of activities
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


def flow (q : V → ℝ) (t : ℝ) (v : V) : ℝ := (1+q v)*Real.exp (t*q v)-1

omit [DecidableEq V] in
theorem flow_le (hq : ∀ v, 0 ≤ q v) (ht : 0 ≤ t) (v : V) :
    q v ≤ flow q t v := by
  have h := hq v
  unfold flow
  linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 1+q v)
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ t*q v))]

omit [DecidableEq V] in
theorem flow_deriv (q : V → ℝ) (v : V) (t : ℝ) :
    HasDerivAt (fun u => flow q u v) ((1+flow q t v)*q v) t := by
  have h := ((((hasDerivAt_id' t).mul_const (q v)).exp).const_mul (1+q v)).sub_const 1
  convert h using 1 <;> try rfl
  unfold flow
  ring

theorem poly_deriv (H : Graph V) (q : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u => poly H (flow q u)) (slope H q (flow q t)) t := by
  refine HasDerivAt.fun_sum (u:=hull H) (A:=fun Y u => ∏ v ∈ Y, flow q u v)
    (A':=fun Y => ∑ v ∈ Y, (1+flow q t v)*q v * ∏ i ∈ Y.erase v, flow q t i)
    (fun Y _ => ?_)
  have h := HasDerivAt.finsetProd (u:=Y) (f:=fun v u => flow q u v)
    (fun v _ => flow_deriv q v t)
  convert h using 1 <;> try rfl
  · funext x
    rw [Finset.prod_apply]
  exact sum_congr rfl fun v _ => by rw [smul_eq_mul,mul_comm]

theorem growth (hq : ∀ v, 0 ≤ q v)
    (hb : ∀ X ∈ hull H, m ≤ price q (pins X ∪ live H X)) (ht : 0 ≤ t) :
    t*m ≤ Real.log (poly H (flow q t)) - Real.log (poly H q) := by
  let f := fun u => Real.log (poly H (flow q u)) - u*m
  let g := fun u => slope H q (flow q u) / poly H (flow q u) - m
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < poly H (flow q x) :=
    lt_of_lt_of_le zero_lt_one (poly_one (fun v => (hq v).trans (flow_le hq hx v)) _)
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (g x) x := by
    refine ((poly_deriv H q x).log (hp x hx).ne').sub ?_
    simpa using (hasDerivAt_id' x).mul_const m
  have hh : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' : 0 ≤ x := interior_subset hx
    exact sub_nonneg.mpr ((le_div_iff₀ (hp x hx')).mpr (slope_bound hq (flow_le hq hx') hb))
  have he : flow q 0 = q := by funext v;simp [flow]
  have h := hh (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  unfold f at h
  rw [he] at h
  linarith


end Growth
end
end Flagship.Containers.Fragments
