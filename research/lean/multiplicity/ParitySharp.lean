import ParityBlocks

/-!
# A sharp parity inequality and a stronger obstruction at four variables per block
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}
open Multiplicity
variable {b t : ℕ} {w w' : Pattern t b} {u : Fin t} {o : Option (Fin b)}
variable {C : Fin m → CNF (t*b)}

theorem disjoint (h : Scheme C s) (hl : Bounded C 1) :
    (3:ℝ)^s * |1-(b:ℝ)|^t ≤ ((b:ℝ)+1)^t := by
  have hu := partition C h.exact_cover hl h.narrow h.budget
  rw [alternating,total,abs_pow] at hu
  simpa using hu

theorem matching (s : ℕ) : (blocks s 2).card ≤ s := by
  let Y := (univ : Finset (Fin s)).image fun u => edge u (0:Fin 2) 1
  have hh : blocks s 2 ⊆ Y := by
    intro c hc
    obtain ⟨u,a,d,he,rfl⟩ := in_blocks.mp hc
    refine mem_image.mpr ⟨u,mem_univ _,?_⟩
    fin_cases a <;> fin_cases d <;> first | contradiction | rfl | exact pair_comm _ _
  exact (card_le_card hh).trans (card_image_le.trans (by simp))

theorem sharp (s : ℕ) : ∃ G : CNF (s*2), width 2 G ∧ G.card + s ≤ s*2 ∧
    0 < (models G).card ∧ (3:ℝ)^s * |subtotal (models G)| = (models G).card := by
  refine ⟨blocks s 2,two _ _,by have := matching s; omega,?_,?_⟩
  · rw [total]
    positivity
  rw [total,alternating,abs_pow]
  norm_num

theorem strict {C : Fin m → CNF ((s*2)*4)} (hp : 0 < s) (h : Scheme C s) :
    ¬ Bounded C 1 := by
  intro hl
  have hu := disjoint h hl
  rw [mul_comm s 2,pow_mul,pow_mul,← mul_pow] at hu
  norm_num at hu
  exact (not_lt_of_ge hu) (pow_lt_pow_left₀ (show (25:ℝ) < 27 by norm_num)
    (by norm_num) hp.ne')

end
end Flagship.Binary.Parity
