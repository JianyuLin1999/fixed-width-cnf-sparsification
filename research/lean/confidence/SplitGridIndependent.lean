import SplitGridCosts

/-!
# Independent sets with a lower bound on neighbor weight
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

variable {R : V → V → Prop} {D : Finset (Finset V)}

/-- The complement of a weighted independent dominating set. -/
def missed (W : Finset V) (D : Finset (Finset V)) (i : ↥D) := W \ i.val

theorem independent_family (hw : ∀ v, 0 ≤ w v) (hd : ∀ X ∈ D, X ⊆ W)
    (hi : ∀ X ∈ D, ∀ v ∈ X, ∀ u ∈ X, ¬ R v u)
    (hn : ∀ X ∈ D, ∀ v ∈ W \ X, 1 ≤ mass w (X.filter (R v)))
    (hc : ∀ X ∈ D, mass w (W \ X) ≤ T) :
    Family W w (missed W D) T := by
  refine ⟨hw,?_,fun i => hc _ i.property,?_⟩
  · intro i j he
    apply Subtype.ext
    have he' := congrArg (fun L => W \ L) he
    change W \ (W \ i.val) = W \ (W \ j.val) at he'
    have hx (X : Finset V) (h : X ⊆ W) : W \ (W \ X) = X := by
      ext v
      simp only [mem_sdiff]
      exact ⟨fun ⟨hv,hv'⟩ => by_contra fun hvx => hv' ⟨hv,hvx⟩,
        fun hv => ⟨h hv,fun h' => h'.2 hv⟩⟩
    rwa [hx _ (hd _ i.property),hx _ (hd _ j.property)] at he'
  intro J i _ v hv _
  have hW := (mem_sdiff.mp hv).1
  refine (hn _ i.property v hv).trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun u _ _ => hw u))
  intro u hu
  obtain ⟨hui,hR⟩ := mem_filter.mp hu
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨hd _ i.property hui,?_⟩,
    fun hh => (mem_sdiff.mp hh).2 hui⟩
  intro j hj
  have hvj : v ∈ j.val := by
    by_contra he
    exact (mem_omissions.mp hj).2 (mem_sdiff.mpr ⟨hW,he⟩)
  exact mem_sdiff.mpr ⟨hd _ i.property hui,fun hh => hi _ j.property _ hvj _ hh hR⟩

omit [DecidableEq V] in
theorem constant_cost (k : ℕ) (S : Finset V) :
    mass (fun _ : V => (1:ℝ) / k) S = (S.card:ℝ) / k := by
  simp [mass, div_eq_mul_inv]

/-- Independent sets with at least k neighbors at every omitted vertex,
and at most d omitted vertices. The relation need not be symmetric. -/
def DominatingIndependent (W : Finset V) (R : V → V → Prop) (k d : ℕ)
    (D : Finset (Finset V)) : Prop :=
  (∀ X ∈ D, X ⊆ W) ∧
  (∀ X ∈ D, ∀ v ∈ X, ∀ u ∈ X, ¬ R v u) ∧
  (∀ X ∈ D, ∀ v ∈ W \ X, k ≤ (X.filter (R v)).card) ∧
  (∀ X ∈ D, (W \ X).card ≤ d)

variable {d : ℕ}

theorem DominatingIndependent.family (h : DominatingIndependent W R k d D) (hk : 0 < k) :
    Family W (fun _ => (1:ℝ)/k) (missed W D) ((d:ℝ)/k) := by
  refine independent_family (fun _ => by positivity) h.1 h.2.1 ?_ ?_
  · intro X hX v hv
    rw [constant_cost,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast h.2.2.1 X hX v hv
  intro X hX
  rw [constant_cost]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.2.2.2 X hX) (by positivity)

theorem quotient_level (hk : 0 < k) (d : ℕ) :
    (d:ℝ)/k < ((d/k:ℕ):ℝ)+1 := by
  rw [div_lt_iff₀ (by positivity)]
  exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (d/k))

/-- A 2-dominating independent family with complement size at most d. -/
theorem DominatingIndependent.two (h : DominatingIndependent W R 2 d D) :
    D.card ≤ 2^(d/2) := by
  have hg : OnGrid (fun _ : V => (1:ℝ)/2) 2 := fun _ => ⟨1,by norm_num⟩
  simpa using (h.family (by decide)).half hg (quotient_level (by decide) d) univ

/-- A 3-dominating independent family with complement size at most d. -/
theorem DominatingIndependent.three (h : DominatingIndependent W R 3 d D) :
    D.card ≤ 2^(d/3) := by
  have hg : OnGrid (fun _ : V => (1:ℝ)/3) 3 := fun _ => ⟨1,by norm_num⟩
  simpa using (h.family (by decide)).third hg (quotient_level (by decide) d) univ

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
