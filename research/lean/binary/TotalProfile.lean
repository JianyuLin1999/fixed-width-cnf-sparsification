import TrimmedLimit

/-!
# Pricing the whole degree sequence by a monotone function
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {f : Meter} {φ : ℝ → ℝ}

/-- Costs are assessed on occurrence counts in units of scale ε. -/
def Aggregate (f : Meter) (φ : ℝ → ℝ) (ε : ℝ) : Resource :=
  fun n G C => (∑ i, φ ((f n G i:ℝ)/scale ε)) ≤ n*C

def charge (f : Meter) (φ : ℝ → ℝ) (ε : ℝ) :=
  optimum (Possible (Aggregate f φ ε)) ε

structure Tariff (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  zero : φ 0 = 0
  mono : MonotoneOn φ (Set.Ici 0)

theorem Tariff.nonneg (h : Tariff φ) (hx : 0 ≤ x) : 0 ≤ φ x :=
  h.zero.symm.trans_le (h.mono (show (0:ℝ) ≤ 0 from le_rfl) hx hx)

theorem box_charge {θ : ℝ} (hf : Admissible f) (hφ : Tariff φ) (hs : 0 < scale ε)
    (ha : 0 < α) (ht : 0 ≤ θ) (hg : Box G θ (scale ε) (α*scale ε)) :
    Aggregate f φ ε n G ((1-θ)*φ (θ+α) + φ α) := by
  obtain ⟨_,U,hU,hg,hu⟩ := hg
  have h₁ := hφ.nonneg ha.le
  have h₂ := hφ.nonneg (add_nonneg ht ha.le)
  have ha' (i : Fin n) : φ ((f n G i:ℝ)/scale ε) ≤
      (if i ∈ U then φ (θ+α) else 0) + φ α := by
    have hp : 0 ≤ (f n G i:ℝ)/scale ε := by positivity
    have hv : (f n G i:ℝ) ≤ Containers.variableOcc G i := Nat.cast_le.mpr (hf n G i).2
    by_cases hi : i ∈ U
    · rw [if_pos hi]
      refine le_trans (hφ.mono hp (add_nonneg ht ha.le) ?_) (le_add_of_nonneg_right h₁)
      rw [div_le_iff₀ hs,add_mul]
      exact hv.trans (hg i)
    rw [if_neg hi,zero_add]
    exact hφ.mono hp ha.le ((div_le_iff₀ hs).mpr (hv.trans (hu i hi)))
  have h := sum_le_sum (s := univ) fun i _ => ha' i
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_right hU h₂])

theorem charge_floor (hf : Admissible f) (hφ : Tariff φ) (hs : 0 < scale ε)
    (hx : 0 < x) (ha : α < 1) (hr : Lower ε x α)
    (hc : Possible (Aggregate f φ ε) ε C) :
    (1-α)*(1-x)*φ ((1-α)*x) ≤ C := by
  obtain ⟨n,hn,F,G,_,hw,hb⟩ := hr.force hc
  let H := high (G ∩ F) ((1-α)*x*scale ε)
  have hp := mul_pos (sub_pos.mpr ha) hx
  have hh := mul_le_mul_of_nonneg_right hw.2.le (hφ.nonneg hp.le)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  calc
    _ ≤ (H.card:ℝ)*φ ((1-α)*x) := by unfold H; linarith only [hh]
    _ = ∑ _i ∈ H, φ ((1-α)*x) := by simp
    _ ≤ ∑ i ∈ H, φ ((f n G i:ℝ)/scale ε) := by
      apply sum_le_sum
      intro i hi
      have hu := (high_mem.mp hi).le.trans (Nat.cast_le.mpr
        ((degree_mono inter_subset_left _).trans (hf n G i).1))
      exact hφ.mono hp.le (by show 0 ≤ (f n G i:ℝ)/scale ε;positivity)
        ((le_div_iff₀ hs).mpr hu)
    _ ≤ ∑ i, φ ((f n G i:ℝ)/scale ε) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hφ.nonneg (by positivity))
    _ ≤ _ := hb

end
end Flagship.Binary.Paper
