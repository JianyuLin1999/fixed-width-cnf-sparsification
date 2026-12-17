import EnvelopeUpper
import EnvelopeLower

/-!
# Charging occurrences after excluding a fraction of the variables
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


/-- Positive, maximum signed, and total variable occurrences are all admissible. -/
abbrev Meter := ∀ n : ℕ, CNF n → Fin n → ℕ

def Admissible (f : Meter) :=
    ∀ (n : ℕ) (G : CNF n) (v : Fin n), degree G (v,true) ≤ f n G v ∧
      f n G v ≤ Containers.variableOcc G v

def sumSigns : Meter := fun _ G v => Containers.variableOcc G v
def largerSign : Meter := fun _ G v => max (degree G (v,true)) (degree G (v,false))

theorem total_valid : Admissible sumSigns := fun _ G v => ⟨degree_le G (v,true),le_rfl⟩
theorem max_valid : Admissible largerSign := fun _ G v =>
    ⟨le_max_left _ _,max_le (degree_le G (v,true)) (degree_le G (v,false))⟩

/-- An exceptional set may be chosen anew after seeing the piece. -/
def Trim (f : Meter) (β : ℝ) : Resource := fun n G R =>
    ∃ E : Finset (Fin n), (E.card:ℝ) ≤ β*n ∧ ∀ i, i ∉ E → (f n G i:ℝ) ≤ R

theorem Lower.exact {P : ℕ → ℝ} (hr : Lower ε x α) (hp : PolyBound P) :
    ∃ᶠ n : ℕ in atTop, ∃ F : CNF n, positiveInput 2 F ∧
      ∀ (M : ℕ) (V : Fin M → CNF n), (M:ℝ) ≤ P n * (2:ℝ)^(ε*n) →
        covered V = sol F → (∀ i, width 2 (V i)) → ∃ i, Dominates F (V i) ε x α := by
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

theorem Lower.force {P : Resource} (hr : Lower ε x α) (ha : Possible P ε C) :
    ∃ (n : ℕ), 0 < n ∧ ∃ F G : CNF n, positiveInput 2 F ∧ Dominates F G ε x α ∧ P n G C := by
  obtain ⟨_,A,d,n₀,hA,h⟩ := ha
  obtain ⟨n,⟨F,hf,hl⟩,hn,hp⟩ := ((hr.exact (prefactor hA d)).and_eventually
    ((eventually_ge_atTop n₀).and (eventually_gt_atTop 0))).exists
  obtain ⟨M,V,hM,he,hv⟩ := h n hn F (fun c hc => (hf.1 c hc).1.le) (used hf)
  obtain ⟨i,hi⟩ := hl M V hM he (fun i => (hv i).1)
  exact ⟨n,hp,F,V i,hf,hi,(hv i).2⟩

variable {f : Meter}

theorem trim_lower (hf : Admissible f) (hr : Lower ε x α)
    (hb : β ≤ (1-α)*(1-x)) (hc : Possible (Trim f β) ε C) :
    (1-α)*x*scale ε < C := by
  obtain ⟨n,hn,F,G,_,hw,E,he,hu⟩ := hr.force hc
  have hh := (he.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n))).trans_lt hw.2
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hh)
  exact (high_mem.mp hi).trans_le
    ((Nat.cast_le.mpr ((degree_mono inter_subset_left _).trans (hf n G i).1)).trans (hu i hi'))

end
end Flagship.Binary.Paper
