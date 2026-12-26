import ClockStationary

/-!
# Monotonicity and the relative bound on subfamilies
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

section
variable {c : ℝ}
variable [DecidableEq V]

theorem Chosen.gap (ht : Chosen W P p K f) (hx : X ∈ K) (hy : Y ∈ K) :
    log (f X) - log (f Y) = drift W p f X - drift W p f Y := by
  have hh := restricted_pos ht.ideal ht.prob.pos ht.prob.small (drift W p f)
  rw [ht.form (ht.ideal.ground hx),ht.form (ht.ideal.ground hy),unitize,unitize,
    log_div (restricted_iff.mpr hx).ne' hh.ne',log_div (restricted_iff.mpr hy).ne' hh.ne']
  simp [restricted,hx,hy]

theorem Chosen.slope (ht : Chosen W P p K f) (hi : i ∈ W)
    (hu : ∀ Y ⊆ W, insert i Y ∈ K → log (f (insert i Y)) - log (f Y) ≤ c)
    (hx : X ⊆ W) : f (insert i X) ≤ exp c * f X := by
  by_cases hy : insert i X ∈ K
  · have hv := ht.positive (ht.ideal.lower (subset_insert _ _) hy)
    have hh := exp_le_exp.mpr (sub_le_iff_le_add.mp (hu _ hx hy))
    rwa [exp_add,exp_log hv,exp_log (ht.positive hy)] at hh
  have hl : f (insert i X) ≤ 0 := le_of_not_gt fun h =>
    hy (ht.inside _ (insert_subset_iff.mpr ⟨hi,hx⟩) h)
  exact hl.trans (mul_nonneg (exp_pos _).le (ht.prob.nn _ hx))

theorem Chosen.proj_slope (ht : Chosen W P p K f) (hi : i ∈ W)
    (hu : ∀ Y ⊆ W, insert i Y ∈ K → log (f (insert i Y)) - log (f Y) ≤ c)
    (hx : insert i X ∈ K) :
    log (proj W p eighth f (insert i X)) ≤ c + log (proj W p eighth f X) := by
  have hz := ht.ideal.lower (subset_insert _ _) hx
  rw [←exp_le_exp,exp_add,exp_log (ht.full hx),exp_log (ht.full hz)]
  have hl := mul_rate ht.prob.pos e_lt
  unfold proj margin
  rw [←avg_scale]
  refine avg_le (rem_pos hl ht.prob.small).le (rem_lt hl ht.prob.small).le ?_
  intro Y hy
  rw [insert_union]
  exact ht.slope hi hu (union_subset (ht.ideal.ground hz) hy)

theorem Chosen.drift_slope (ht : Chosen W P p K f) (hi : i ∈ W) (hn : i ∉ X)
    (hu : ∀ Y ⊆ W, insert i Y ∈ K → log (f (insert i Y)) - log (f Y) ≤ c)
    (hx : insert i X ∈ K) :
    log (f (insert i X)) - log (f X) ≤ c/4 := by
  let l := fun Y => log (proj W p eighth f Y)
  have he : avg X eighth (fun Y => l (insert i Y)) ≤ avg X eighth (fun Y => c+l Y) :=
    avg_le e_pos.le e_lt.le fun _ hy => ht.proj_slope hi hu
      (ht.ideal.lower (insert_subset_insert i hy) hx)
  rw [avg_plus,avg_const] at he
  rw [ht.gap hx (ht.ideal.lower (subset_insert _ _) hx)]
  change 2*avg (insert i X) eighth l - 2*avg X eighth l ≤ _
  rw [avg_insert hn]
  rw [show (eighth : V → ℝ) i = 1/8 from rfl]
  linarith
end

section
variable [DecidableEq V]

theorem Chosen.not_rising (ht : Chosen W P p K f) (hi : i ∈ W) (hx : X ⊆ W)
    (hy : insert i X ∈ K) : log (f (insert i X)) - log (f X) ≤ 0 := by
  let J := W.powerset.filter (fun Y => insert i Y ∈ K)
  let D := fun Y => log (f (insert i Y)) - log (f Y)
  have hj : X ∈ J := mem_filter.mpr ⟨mem_powerset.mpr hx,hy⟩
  obtain ⟨Y,hY,hmax⟩ := exists_max_image J D ⟨X,hj⟩
  have hu : ∀ Z ⊆ W, insert i Z ∈ K → log (f (insert i Z)) - log (f Z) ≤ D Y :=
    fun Z hz hh => hmax Z (mem_filter.mpr ⟨mem_powerset.mpr hz,hh⟩)
  refine (hmax X hj).trans ?_
  by_cases h : i ∈ Y
  · simp [D,insert_eq_of_mem h]
  have he : D Y ≤ D Y/4 := ht.drift_slope hi h hu (mem_filter.mp hY).2
  linarith

theorem Chosen.insert_le (ht : Chosen W P p K f) (hi : i ∈ W) (hx : X ⊆ W) :
    f (insert i X) ≤ f X := by
  simpa using ht.slope (c:=0) hi (fun _ hY hy => ht.not_rising hi hY hy) hx

theorem Chosen.union_le (ht : Chosen W P p K f) (hs : S ⊆ W) (hx : X ⊆ W) :
    f (S ∪ X) ≤ f X := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    obtain ⟨hi,hS⟩ := insert_subset_iff.mp hs
    rw [insert_union]
    exact (ht.insert_le hi (union_subset hS hx)).trans (ih hS)

theorem Chosen.decreasing (ht : Chosen W P p K f) : Erasure.Decreases W f := by
  refine ⟨ht.prob.nn,fun X Y hxy hy => ?_⟩
  simpa only [union_eq_left.mpr hxy] using ht.union_le hy (hxy.trans hy)
end

section
variable [DecidableEq V]

def limitTo (G : Graph V) (f : Finset V → ℝ) (X : Finset V) := f X * Erasure.mark G X

theorem Chosen.sub_mass (ht : Chosen W P p K f) (hg : IdealOn W G) :
    0 < ex W p f (Erasure.mark G) := by
  refine avg_positive_at ht.prob.pos ht.prob.small
    (fun X hx => mul_nonneg (ht.prob.nn _ hx) (Erasure.mark_nn _ _)) (empty_subset _) ?_
  exact mul_pos (ht.positive ht.ideal.empty) (Erasure.mark_pos.mpr hg.empty)

theorem Chosen.restrict (ht : Chosen W P p K f) (hg : IdealOn W G) :
    Trial W P p G (unitize W p (limitTo G f)) ∧
    cost W p (unitize W p (limitTo G f)) f = -log (ex W p f (Erasure.mark G)) := by
  have hm : 0 < avg W p (limitTo G f) := ht.sub_mass hg
  let g := unitize W p (limitTo G f)
  have hn : Density W p g := normal ht.prob.pos ht.prob.small
    (fun X hx => mul_nonneg (ht.prob.nn _ hx) (Erasure.mark_nn _ _)) hm
  have hs : Supports W (limitTo G f) g := fun _ _ hu => (normal_pos hm).mp hu
  have hi : Inside W G g := fun X hx hu => Erasure.mark_pos.mp
    (pos_of_mul_pos_right (hs X hx hu) (ht.prob.nn _ hx))
  refine ⟨⟨ht.times,hg,hn,hi⟩,?_⟩
  have he := normal_log hn hs hm
  have hl : ex W p g (fun X => log (limitTo G f X)) =
      ex W p g (fun X => log (f X)) :=
    ex_congr (fun X hx hu => by simp [limitTo,Erasure.mark,hi X hx hu]) hn
  rw [hl] at he
  change ent W p g = _ - log (ex W p f (Erasure.mark G)) at he
  change ent W p g - ex W p g (fun X => log (f X)) = _
  linarith

theorem Chosen.square (ht : Chosen W P p K f) (hs : G ⊆ K) (hg : IdealOn W G) :
    ex W p f (Erasure.mark G) ≤ (mass W (P/16) G / mass W (P/16) K)^2 := by
  obtain ⟨hu,he⟩ := ht.restrict hg
  have hl := ht.compare hs hu
  rw [he] at hl
  have hn := cost_nn (hu.prob.proj e_pos e_lt) (ht.prob.proj e_pos e_lt)
    (ht.carries hs hu)
  have hp := ht.times.ref_pos
  have hp' := ht.times.ref_lt
  have h₁ := mass_pos hg hp hp'
  have h₂ := mass_pos ht.ideal hp hp'
  rw [←log_le_log_iff (ht.sub_mass hg) (pow_pos (div_pos h₁ h₂) _),
    log_pow,log_div h₁.ne' h₂.ne',Nat.cast_ofNat]
  linarith
end

end
end Flagship.Containers.Routing.Vertex
