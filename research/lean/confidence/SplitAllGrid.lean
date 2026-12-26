import SplitFiniteEquivalence

/-!
# Rounding the weights on a finite family from above
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def rounded (k : ℕ) (w : V → ℝ) (v : V) : ℝ := (⌈(k:ℝ)*w v⌉₊:ℝ)/k

omit [DecidableEq V] in
theorem rounded_grid (hk : 0 < k) (w : V → ℝ) : OnGrid (rounded k w) k := by
  intro v
  exact ⟨_,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)⟩

omit [DecidableEq V] in
theorem rounded_lo (hk : 0 < k) (w : V → ℝ) (v : V) : w v ≤ rounded k w v := by
  rw [rounded,le_div_iff₀ (by positivity),mul_comm]
  exact Nat.le_ceil _

theorem Family.rounded_cost (h : Family W w f T) (hk : 0 < k) (S : Finset V) :
    mass (rounded k w) S ≤ mass w S + (S.card:ℝ)/k := by
  have he : (S.card:ℝ)/k = ∑ _v ∈ S, (1:ℝ)/k := by simp [div_eq_mul_inv]
  rw [he,mass,mass,←sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [rounded,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),
    mul_comm (w v)]
  exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg k) (h.pos v))).le

theorem Family.rounded_family [Fintype I] (h : Family W w f T) (hk : 0 < k) :
    Family W (rounded k w) f (T+((univ.biUnion f).card:ℝ)/k) := by
  refine ⟨fun v => (h.pos v).trans (rounded_lo hk w v),h.inj,?_,?_⟩
  · intro i
    have hi : f i ⊆ univ.biUnion f := fun _ hv => mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
    exact (h.rounded_cost hk _).trans (add_le_add (h.weight i)
      (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hi) (Nat.cast_nonneg _)))
  intro J i hi v hv hn
  exact (h.unit J i hi v hv hn).trans (sum_le_sum fun u _ => rounded_lo hk w u)

theorem Family.restrict_to (h : Family W w f T) (J : Finset I) :
    Family W w (fun i : ↥J => f i.val) T := by
  refine ⟨h.pos,h.inj.comp Subtype.val_injective,fun i => h.weight i,?_⟩
  intro S i hi v hv hn
  obtain ⟨j,hj⟩ := hn
  have hh := mem_omissions.mp hj
  refine (h.unit (S.image Subtype.val) i.val (mem_image_of_mem _ hi) v hv
    ⟨j.val,mem_omissions.mpr ⟨mem_image_of_mem _ hh.1,hh.2⟩⟩).trans (h.mono ?_)
  intro u hu
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨(mem_core.mp ha).1,?_⟩,hb⟩
  intro z hz
  obtain ⟨hz,hm⟩ := mem_omissions.mp hz
  exact (mem_core.mp ha).2 z.val (mem_omissions.mpr ⟨mem_image_of_mem _ hz,hm⟩)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
