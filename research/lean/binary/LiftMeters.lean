import LiftModel
import OccurrenceMoments

/-!
# Trimming and summing degrees on the whole projected formula
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ : ℝ} {γ : ℝ → ℝ}
variable {V V' : Piece n b} {full : Bool}
variable {P : Resource} {Q : Cost}
variable {both : Bool} {φ : ℝ → ℝ}

def meter (both : Bool) : Meter := if both then sumSigns else largerSign

def readout (both : Bool) (V : Piece n b) (v : Fin n ⊕ Fin b) : ℕ :=
  if both then Containers.variableOcc V v
  else max (Containers.literalOcc V (v,true)) (Containers.literalOcc V (v,false))

theorem meter_valid (both : Bool) : Admissible (meter both) := by
  unfold meter
  split
  · exact total_valid
  exact max_valid

theorem read_plain (both : Bool) (F : CNF n) (v : Fin n) :
    readout both (plain b F) (.inl v) = meter both n F v := by
  unfold meter readout
  split
  · exact plain_variable _ _ _
  exact congrArg₂ max (plain_degree F b (v,true)) (plain_degree F b (v,false))

theorem read_le (both full : Bool) (V : Piece n b) (v : Fin n) :
    meter both n (observed V) v ≤ readout both (bill full V) (.inl v) := by
  have ht := sign_le full V (v,true)
  have hf := sign_le full V (v,false)
  unfold meter readout
  split
  · exact Nat.add_le_add ht hf
  exact max_le_max ht hf

/-- Exceptions are chosen among all coordinates and paid for per input variable. -/
def trimmed (both : Bool) (β : ℝ) : Cost := fun n b V R =>
  ∃ E : Finset (Fin n ⊕ Fin b), (E.card:ℝ) ≤ β*n ∧ ∀ i ∉ E, (readout both V i:ℝ) ≤ R

theorem trim_fits (both full : Bool) (β : ℝ) :
    Fits full (trimmed both β) (Trim (meter both) β) := by
  constructor
  · rintro n F C ⟨E,hE,h⟩
    refine ⟨E.image Sum.inl,le_trans (Nat.cast_le.mpr card_image_le) hE,?_⟩
    rintro (v|v) hv
    · rw [read_plain]
      exact h _ (fun he => hv (mem_image_of_mem _ he))
    exact Fin.elim0 v
  rintro n b V C ⟨E,hE,h⟩
  let A := univ.filter fun v : Fin n => Sum.inl v ∈ E
  have ha : A.card ≤ E.card := card_le_card_of_injOn (fun v => Sum.inl v)
    (fun _ hv => (mem_filter.mp hv).2) Sum.inl_injective.injOn
  refine ⟨A,(Nat.cast_le.mpr ha).trans hE,fun v hv => ?_⟩
  exact (Nat.cast_le.mpr (read_le _ _ _ _)).trans
    (h _ (fun he => hv (mem_filter.mpr ⟨mem_univ _,he⟩)))

def aggregate (both : Bool) (φ : ℝ → ℝ) (ε : ℝ) : Cost := fun n _ V C =>
  (∑ i, φ ((readout both V i:ℝ)/scale ε)) ≤ n*C

theorem aggregate_fits (both full : Bool) (hφ : Tariff φ) (hs : 0 < scale ε) :
    Fits full (aggregate both φ ε) (Aggregate (meter both) φ ε) := by
  constructor
  · intro n F C h
    unfold aggregate
    rw [Fintype.sum_sum_type]
    simpa only [Aggregate,read_plain,Fintype.sum_empty,add_zero] using h
  intro n b V C h
  unfold aggregate at h
  rw [Fintype.sum_sum_type] at h
  apply le_trans _ h
  apply le_trans _ (le_add_of_nonneg_right (sum_nonneg (fun _ _ => hφ.nonneg (by positivity))))
  exact sum_le_sum fun _ _ => hφ.mono (by rw [Set.mem_Ici]; positivity)
    (by rw [Set.mem_Ici]; positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (read_le _ _ _ _)) hs.le)

end
end Flagship.Binary.Lift
