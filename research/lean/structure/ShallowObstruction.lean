import ShallowRates

/-!
# Ceiling for any continuous potential passing the local check
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


/-- We do not assume any bound on the derivative at zero. -/
theorem obstruction (hd : 0 < d) (hq : 0 < q) (hu : q ≤ 1)
    (hm : 1 ≤ m*q) (ht : 0 < t) {f g : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc 0 t))
    (hf : ∀ a ∈ Set.Ioo 0 t, HasDerivAt f (g a) a)
    (hp : ∀ a ∈ Set.Ioo 0 t, Pass (Example.fan (2*d+1) m)
      (Example.board (2*d+1) m) q a (g a)) :
    f t - f 0 ≤ (1+d*q)*t - d*q*Real.log (1+t/(d*q)) := by
  let b := d*q
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope
    (fun x => ceiling b x - f x) (fun x => 1+b-b/(x+b)-g x) ht
    (fun x hx => ((ceiling_rate hb hx.1).continuousAt.continuousWithinAt).sub (hc x hx))
    (fun x hx => (ceiling_rate hb hx.1.le).sub (hf x hx))
  have hh : 0 ≤ 1+b-b/(a+b)-g a := sub_nonneg.mpr (excluded hd hq hu hm ha.1 (hp _ ha))
  rw [he,le_div_iff₀ (sub_pos.mpr ht),zero_mul] at hh
  have hl : Real.log (1+t/b) = Real.log (t+b) - Real.log b := by
    rw [←Real.log_div (by positivity) hb.ne',show (t+b)/b = 1+t/b by field_simp;ring]
  change f t-f 0 ≤ (1+b)*t - b*Real.log (1+t/b)
  rw [hl]
  simp only [ceiling,mul_zero,zero_add] at hh
  linarith

theorem example_exists (hd : 0 < d) (hq : 0 < q) (hu : q ≤ 1) :
    ∃ (H : Graph (ℕ × ℕ)) (W : Finset (ℕ × ℕ)), Based H W ∧ trim H = H ∧ LinearPairs H d ∧
      ∀ a c, 0 < a → Pass H W q a c → c ≤ 1+d*q-d*q/(a+d*q) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/q)
  have ha := Example.rank (show 0 < 2*d+1 by omega) m
  exact ⟨_,_,ha.base,Example.minimal (by omega) m,automatic ha,
    fun _ _ => excluded hd hq hu ((div_lt_iff₀ hq).mp hm).le⟩

end
end Flagship.Containers.Routing.Traces
