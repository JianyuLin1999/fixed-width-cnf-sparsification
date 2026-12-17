import TunedBlock

/-!
# Counting internal clauses and incidences on a common hard input
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {M : ℕ} {D : ℝ}

theorem finite_obstruction {a : ℝ} {F : CNF (size k d m)} {μ : Law (size k d m)}
    (one : OnePiece a k d m F μ) {G : Fin M → CNF (size k d m)}
    (hw : ∀ i, width k (G i)) (hs : ∀ i, sol (G i) ⊆ sol F)
    (hmass : (M : ℝ) * pieceMass a k d m < μ.mass (covered G)) :
    ∃ i, threshold k d m < ((charged k d m (G i)).card : ℝ) := by
  by_contra! hsmall
  have hu := (mass_union_le μ G).trans (sum_le_sum fun i _ =>
    one.2 (G i) (hw i) (hs i) (hsmall i))
  exact (not_le_of_gt hmass) (by simpa using hu)
theorem incidences (G : CNF (size k d m)) :
    k * (charged k d m G).card ≤ ∑ v, occurs G v := by
  have hc (c : Clause (size k d m)) (h : c ∈ charged k d m G) :
      (∑ v : Fin (size k d m), if (v, true) ∈ c then 1 else 0) = k := by
    obtain ⟨_, he, hp, _⟩ := mem_filter.mp h
    have him : (univ.filter fun v => (v, true) ∈ c) = c.image Prod.fst := by
      ext v
      rw [mem_filter, mem_image]
      constructor
      · intro hv
        exact ⟨(v, true), hv.2, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨mem_univ _, by simpa only [← hp l hl, Prod.mk.eta] using hl⟩
    have inj : Set.InjOn Prod.fst (c : Set (Fin (size k d m) × Bool)) := by
      intro l hl r hr eq
      exact Prod.ext eq ((hp l hl).trans (hp r hr).symm)
    rw [sum_boole, him, card_image_of_injOn inj, he, Nat.cast_id]
  calc
    k * (charged k d m G).card = ∑ _c ∈ charged k d m G, k := by simp [mul_comm]
    _ = ∑ c ∈ charged k d m G, ∑ v : Fin (size k d m),
        if (v, true) ∈ c then 1 else 0 := (sum_congr rfl hc).symm
    _ = ∑ v, occurs (charged k d m G) v := by
      rw [sum_comm]
      simp [occurs, sum_boole]
    _ ≤ ∑ v, occurs G v := by
      apply sum_le_sum
      intro v _
      apply card_le_card
      intro c h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩

/-- The three conclusions are forced on one and the same output. -/
def Large (D : ℝ) (k d m : ℕ) (G : CNF (size k d m)) : Prop :=
  threshold k d m < ((charged k d m G).card : ℝ) ∧
  (size k d m:ℝ)*D < (G.card : ℝ) ∧
  ∃ v : Fin (size k d m), (k : ℝ) * D < (occurs G v : ℝ)

theorem large_of_charged (ha : (size k d m:ℝ)*D ≤ threshold k d m) (hk : 0 < k) {G : CNF (size k d m)}
    (h : threshold k d m < ((charged k d m G).card : ℝ)) : Large D k d m G := by
  have hlow := ha.trans_lt h
  have hsub : (charged k d m G).card ≤ G.card := card_filter_le _ _
  refine ⟨h, hlow.trans_le (by exact_mod_cast hsub), ?_⟩
  by_contra! hocc
  have hcount : (k : ℝ) * ((charged k d m G).card : ℝ) ≤
      ∑ v, (occurs G v : ℝ) := by exact_mod_cast incidences G
  have hupper := hcount.trans (sum_le_sum (fun v _ => hocc v))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm] at hupper
  exact (not_le_of_gt hlow) (le_of_mul_le_mul_left hupper (Nat.cast_pos.mpr hk))

def normalized (k d : ℕ) : ℝ :=
  (((2:ℝ)^(100*k))⁻¹ / k) * ((2:ℝ)^(5*d))^(k-1)

theorem amount (hk : 0 < k) (d m : ℕ) :
    (size k d m:ℝ)*normalized k d = threshold k d m := by
  have ht : (height k d:ℝ)/k = (2:ℝ)^(5*d) := by
    unfold height
    push_cast
    field_simp
  rw [normalized,threshold,ht,size,height]
  push_cast
  have hx : ((2:ℝ)^(5*d))^k = ((2:ℝ)^(5*d))^(k-1)*(2:ℝ)^(5*d) := by
    rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [hx]
  field_simp

theorem hard_block (a : Valid k d) :
    ∃ H : CNF (height k d), positiveInput k H ∧
      ∀ m : ℕ, 512000 ≤ (m:ℝ)*capacity k d → ∃ μ : Law (size k d m),
        OnePiece (1/512000) k d m (copies k d m H) μ := by
  obtain ⟨b⟩ := block_exists a
  exact ⟨b.H,b.input,fun m hm => b.onePiece a hm⟩

end
end Flagship.Tuned
