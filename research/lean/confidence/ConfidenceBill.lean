import ConfidenceExposure

/-!
# Direct accounting for differences beyond a prescribed size
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

def short (H : Graph V) (X : Finset V) (d : ℕ) :=
  (live H X).filter (fun F => F.card ≤ d)
def bill (H : Graph V) (X : Finset V) (d : ℕ) (w : V → ℝ) :=
  Fragments.price w ((live H X).filter (fun F => d < F.card))

theorem short_rank (hr : ranked H W k) (X : Finset V) (d : ℕ) : ranked (short H X d) W d := by
  intro F hf
  obtain ⟨hm,hh⟩ := mem_filter.mp hf
  obtain ⟨hn,hs,_⟩ := live_rank hr X F hm
  exact ⟨hn,hs,hh⟩

theorem short_legal (h : Legal H (X ∪ Y)) (d : ℕ) : Legal (short H X d) Y :=
  fun E he => live_legal h E (mem_filter.mp he).1

theorem short_price (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hl : Legal H X) (d : ℕ) :
    Costly (short H X d) w (max 0 (T - bill H X d w)) := by
  intro G hg
  refine max_le (nn hw G) (sub_le_iff_le_add.mpr ?_)
  apply le_trans _ (union_bill hw _ _)
  refine live_price hc hl _ ⟨?_,?_⟩
  · intro F hf
    rcases le_or_gt F.card d with h|h
    · obtain ⟨A,ha,hs⟩ := hg.1 F (mem_filter.mpr ⟨hf,h⟩)
      exact ⟨A,mem_union_left _ ha,hs⟩
    exact ⟨F,mem_union_right _ (mem_filter.mpr ⟨hf,h⟩),Subset.rfl⟩
  intro F hf
  rcases mem_union.mp hf with h|h
  · exact hg.2 F h
  exact (lives (mem_filter.mp h).1).2

def ticket (w : V → ℝ) (a : ℝ) (d : ℕ) (F : Finset V) :=
  if d < F.card then ∏ v ∈ F, Profile.factor w a v else 0

theorem ticket_mean (hb : Based H W) (ha : 0 < a) (hw : ∀ v, 0 < w v) (d : ℕ) :
    mean W w a (fun X => okay H X * bill H X d w) =
      mean W w a (fun Z => ∑ F ∈ (core H Z).powerset.erase ∅, ticket w a d F) := by
  rw [←Profile.move hb]
  apply Profile.same _ w a
  intro X _
  congr 1
  unfold bill Fragments.price
  rw [sum_filter]
  apply sum_congr rfl
  intro F _
  unfold ticket
  split
  · rw [Profile.line,←prod_mul_distrib]
    exact prod_congr rfl fun v _ => (mul_div_cancel₀ _ (Profile.factor_pos ha (hw v)).ne').symm
  simp

end
end Flagship.Containers.Routing.Precision
