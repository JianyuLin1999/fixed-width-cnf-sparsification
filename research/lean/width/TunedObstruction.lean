import TunedProjection
import SeriesBounds

/-!
# One input simultaneously hard for ordinary and projected covers
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Existential
variable {M : ℕ} {δ D ε : ℝ} {P : ℕ → ℝ}


def Resists (k d m : ℕ) (F : CNF (size k d m)) (μ : Law (size k d m))
    (cap D δ : ℝ) : Prop :=
  (∀ {M : ℕ} (G : Fin M → CNF (size k d m)), (∀ i, width k (G i)) →
    covered G ⊆ sol F → (M:ℝ) ≤ cap → δ ≤ μ.mass (covered G) →
      ∃ i, Large D k d m (G i)) ∧
  (∀ {M : ℕ} {b : Fin M → ℕ} (G : ∀ i, Piece (size k d m) (b i)),
    (∀ i, Projected.Width (G i) k) → projections b G ⊆ sol F →
    (copiesPaid b:ℝ) ≤ cap → δ ≤ μ.mass (projections b G) →
      ∃ i, Large D k d m (observed (G i)) ∧ (size k d m:ℝ)*D < ((G i).card:ℝ))

def Hard (k d : ℕ) (ε D : ℝ) :=
  ∃ H : CNF (height k d), positiveInput k H ∧
    ∀ P : ℕ → ℝ, PolyBound P → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∃ μ : Law (size k d m),
        OnePiece factor k d m (copies k d m H) μ ∧
        Resists k d m (copies k d m H) μ (P (size k d m)*2^(ε*size k d m)) D δ

theorem smaller {x y p : ℝ} (h : x ≤ y) (hn : 0 ≤ p) (hh : p ≤ D*2^x) :
    p ≤ D*2^y := by
  have h₀ : 0 ≤ D := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) x)
    rw [zero_mul]
    exact hn.trans hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) h) h₀)

theorem obstruction (a : Valid k d) (he : ε ≤ rate k d) (ht : D ≤ normalized k d) :
    Hard k d ε D := by
  obtain ⟨H,hH,hl⟩ := hard_block a
  refine ⟨H,hH,?_⟩
  intro P hP δ hδ
  filter_upwards [eventually_small a hP hδ,repeated a] with m hh hm
  obtain ⟨μ,hμ⟩ := hl m hm
  have h₁ : (size k d m:ℝ)*D ≤ threshold k d m :=
    (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (amount a.positive d m)
  have h₂ : 0 ≤ pieceMass factor k d m := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h₃ (M : ℕ) (h : (M:ℝ) ≤ P (size k d m)*2^(ε*size k d m)) :
      (M:ℝ)*pieceMass factor k d m < δ :=
    (mul_le_mul_of_nonneg_right (smaller (mul_le_mul_of_nonneg_right he (by positivity))
      (Nat.cast_nonneg M) h) h₂).trans_lt hh
  refine ⟨μ,hμ,?_,?_⟩
  · intro M G hw hs hc hmass
    obtain ⟨i,hi⟩ := finite_obstruction hμ hw (fun i x hx => hs ⟨i,hx⟩)
      ((h₃ M hc).trans_le hmass)
    exact ⟨i,large_of_charged h₁ a.positive hi⟩
  intro M b G hw hs hc hmass
  obtain ⟨i,hi⟩ := projected_heavy hμ G hw hs ((h₃ _ hc).trans_le hmass)
  have hh' := large_of_charged h₁ a.positive hi
  exact ⟨i,hh',hh'.2.1.trans_le (Nat.cast_le.mpr (observed_card _))⟩

theorem Hard.infeasible (h : Hard k d ε D) (hk : 0 < k) : ¬ Feasible k ε D := by
  obtain ⟨H,hH,hl⟩ := h
  rintro ⟨P,hP,hp⟩
  obtain ⟨m,⟨μ,hμ,hr⟩,hu⟩ := ((hl P hP 1 zero_lt_one).and
    ((size_tendsto hk d).eventually hp)).exists
  obtain ⟨M,G,hM,hc,hg⟩ := hu (copies k d m H)
    (fun c hc => ((positive_copies hH m).1 c hc).1.le)
  obtain ⟨i,hi⟩ := hr.1 G (fun i => (hg i).1) hc.le hM (by rw [hc,hμ.1])
  exact hi.2.1.not_ge (hg i).2

end
end Flagship.Tuned
