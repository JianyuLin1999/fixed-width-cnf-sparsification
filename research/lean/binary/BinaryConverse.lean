import BinaryTails

/-!
# Sound positive tests imply separate worst-case lower bounds
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem Resists.exact {P : ℕ → ℝ} (hr : Resists ε D R) (hp : PolyBound P) :
    ∃ᶠ n : ℕ in atTop, ∃ F : CNF n, positiveInput 2 F ∧
      ∀ (M : ℕ) (V : Fin M → CNF n), (M:ℝ) ≤ P n * (2:ℝ)^(ε*n) →
        covered V = sol F → (∀ i, width 2 (V i)) → ∃ i, Witness F (V i) D R := by
  obtain ⟨h,hh,F,μ,p,ha,hb⟩ := hr
  apply (sizes hh).frequently
  apply Eventually.frequently
  filter_upwards [hb P hp 1 zero_lt_one] with m hm
  obtain ⟨hn,hc⟩ := ha m
  refine ⟨F m,hc.positive,?_⟩
  intro M V hM he hw
  refine hc.ordinary V hw he.le ?_
  rw [he,hc.full]
  exact (mul_le_mul_of_nonneg_right hM hn.le).trans_lt hm

theorem Resists.density (hr : Resists ε D R) : ¬ Feasible 2 ε D := by
  rintro ⟨P,hp,h⟩
  obtain ⟨n,⟨F,hf,hl⟩,hn⟩ := ((hr.exact hp).and_eventually h).exists
  obtain ⟨M,V,hM,he,hv⟩ := hn F (fun c hc => (hf.1 c hc).1.le)
  obtain ⟨i,hi,-⟩ := hl M V hM he (fun i => (hv i).1)
  exact hi.not_ge ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hv i).2)

theorem Resists.peak (hr : Resists ε D R) : ¬ PeakAt ε R := by
  rintro ⟨P,hp,h⟩
  obtain ⟨n,⟨F,hf,hl⟩,hn⟩ := ((hr.exact hp).and_eventually h).exists
  obtain ⟨M,V,hM,he,hv⟩ := hn F (fun c hc => (hf.1 c hc).1.le)
  obtain ⟨i,-,v,hi⟩ := hl M V hM he (fun i => (hv i).1)
  exact hi.not_ge ((Nat.cast_le.mpr (degree_mono inter_subset_left _)).trans ((hv i).2 _))

end
end Flagship.Binary
