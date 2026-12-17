import NetAlphabet
import ExactLower
import SharpLower

/-!
# Sharp gate lower bounds from all dictionary profiles
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {M p : ℕ → ℕ} {err : ℕ → ℝ}


/-- The output can be a free input. Witness alphabets need not be finite or
common to the pieces. Each witness assignment is evaluated separately. -/
theorem family {aux : I → Type*} (J : Finset I)
    (f : ∀ i, Bit (Assignment (Fin n ⊕ aux i))) (hJ : J.card ≤ m)
    (hf : ∀ i ∈ J, size (f i) q) {H : Graph n k}
    (he : (distance (J.biUnion fun i => target (f i)) (solutions (edges n k) H) : ℝ) ≤
      δ * (solutions (edges n k) H).card) :
    H ∈ successes (edges n k) (dict n q) m δ := by
  refine mem_filter.mpr ⟨mem_univ _,J.image (fun i => target (f i)),?_,card_image_le.trans hJ,?_⟩
  · intro P hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_dict (hf i hi)
  have h : (J.image fun i => target (f i)).biUnion id = J.biUnion fun i => target (f i) := by
    ext X
    simp
  rwa [h]

def Small (k : ℕ) (p : ℕ → ℕ) (d : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (p n:ℝ) * Real.log (n.choose k) ≤ d * n.choose k * Real.log 2

theorem budget (hk : 2 ≤ k) (he : 0 < ε) (hb : Small k p (d-ε)) :
    ∀ᶠ n : ℕ in atTop, ((dict n (p n)).card : ℝ) ≤ (2:ℝ)^((d-ε/2)*n.choose k) := by
  let a := min (1/8) (ε * Real.log 2 / 320)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ha : 0 < a := by unfold a; positivity
  have haa : 7*a ≤ 1 := by linarith [show a ≤ 1/8 from min_le_left _ _]
  have hab : 320*a ≤ ε * Real.log 2 := by
    linarith [show a ≤ ε * Real.log 2 / 320 from min_le_right _ _]
  have ht := Real.tendsto_log_atTop.comp (choose_tendsto (show 0 < k by omega))
  filter_upwards [hb, Induced.metadata_small hk ha, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (max (d * Real.log 2 / a) 1))] with n h h' hn hv
  let V := n.choose k
  change max (d * Real.log 2 / a) 1 ≤ Real.log V at hv
  change (n:ℝ) ≤ a*V at h'
  change (p n:ℝ) * Real.log V ≤ (d-ε) * V * Real.log 2 at h
  have hlog : 0 < Real.log V := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hv)
  have hp : (p n:ℝ) ≤ a*V := by
    apply le_of_mul_le_mul_right _ hlog
    calc
      _ ≤ (d * Real.log 2) * V := by
        nlinarith [show 0 ≤ ε*(V:ℝ)*Real.log 2 by positivity]
      _ ≤ (Real.log V * a) * V := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ ha).mp ((le_max_left _ _).trans hv)) (by positivity)
      _ = _ := by ring
  have hs : (n:ℝ) + 3 * p n + 3 ≤ 7*a*V := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hc : n+3*p n+3 ≤ V := by
    exact_mod_cast hs.trans (mul_le_of_le_one_left (by positivity) haa)
  apply (dict_card _ _ _ hc).trans
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),Real.exp_le_exp]
  change 19*((n:ℝ)+3*p n+3)+p n*Real.log V ≤ Real.log 2 * ((d-ε/2)*V)
  linarith [mul_le_mul_of_nonneg_right hab (show 0 ≤ (V:ℝ) by positivity),
    show 0 ≤ a*V by positivity]

theorem transfer (law : Profile.Lower k M err d) (hk : 2 ≤ k)
    (he : 0 < ε) (hb : Small k p (d-ε)) :
    Tendsto (fun n => prob (successes (edges n k) (dict n (p n)) (M n) (err n)))
      atTop (𝓝 0) := law _ (half_pos he) _ (budget hk he hb)

theorem exact_one (hk : 2 ≤ k) (he : 0 < ε) (hb : Small k p (1-ε)) :
    Tendsto (fun n => prob (successes (edges n k) (dict n (p n)) 1 0)) atTop (𝓝 0) :=
  ExactDictionary.one_tendsto_zero hk (half_pos he) _ (budget hk he hb)

theorem approximate (hk : 2 ≤ k) (hα : 0 ≤ α)
    (hd : 0 ≤ δ) (hd' : δ < 1) (he : 0 < ε)
    (rate : Tendsto (fun n => Real.log (M n) / Induced.scale k n) atTop (𝓝 α))
    (hb : Small k p (Real.exp (-(k:ℝ)*α)-ε)) :
    Tendsto (fun n => prob (successes (edges n k) (dict n (p n)) (M n) δ)) atTop (𝓝 0) :=
  lower_sharp hk hα hd hd' (half_pos he) rate _ (budget hk he hb)

end
end Typical.Circuit
