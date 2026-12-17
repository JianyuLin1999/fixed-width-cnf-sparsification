import OccurrenceEnvelope

/-!
# Joining leaves with different live fractions
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def Curve (S : Set (Assignment n)) (D x z : ℝ) :=
  ∃ A, Leaves S (D+x+2) (8*D+(x+2)) A ∧ (A.card:ℝ) ≤ z ∧
  ∀ G ∈ A, ∃ θ ∈ Set.Icc (0:ℝ) 1, Box G θ (8*D) (x+2)

theorem Curve.join {z z₁ z₂ : ℝ} (h₁ : Curve (splitAt S i b₁) D x z₁)
    (h₂ : Curve (splitAt S i (!b₁)) D x z₂) (he : z₁+z₂ ≤ z) :
    Curve S D x z := by
  obtain ⟨A,hA,ha,hu⟩ := h₁
  obtain ⟨B,hB,hb,hv⟩ := h₂
  refine ⟨_,hA.join hB,le_trans ?_ ((add_le_add ha hb).trans he),
    fun _ hg => (mem_union.mp hg).elim (hu _) (hv _)⟩
  exact_mod_cast card_union_le A B

theorem degree_le (G : CNF n) (l : Fin n × Bool) :
    degree G l ≤ Containers.variableOcc G l.1 := by
  obtain ⟨i,b⟩ := l
  change degree G (i,b) ≤ degree G (i,true) + degree G (i,false)
  cases b <;> omega

theorem shape_size {θ : ℝ} (hw : width 2 G) (hD : 0 < D) (he : θ ≤ 1)
    (ha : Box G θ (8*D) (x+2)) : Sized (D+x+2) (8*D+(x+2)) G := by
  obtain ⟨hm,_,_,hd,_⟩ := ha
  refine ⟨hw,hm.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)),?_⟩
  · linarith only [mul_nonneg hD.le (sq_nonneg (2*θ-1))]
  intro l
  apply le_trans (Nat.cast_le.mpr (degree_le G l))
  exact (hd _).trans (add_le_add_left (mul_le_of_le_one_left (by positivity) he) _)

theorem curve_leaf {z : ℝ} (hs : Region F S) (hw : width 2 F) (hx : 2 ≤ x)
    (hn : 0 < n) (hD : 0 < D) (hh : ¬ Heavy F S x) (ha : Aligned F S D) (hz : 1 ≤ z) :
    Curve S D x z := by
  obtain ⟨y,hy⟩ := hs.present
  have he := hs.exact hw hy
  have hb := live_box hn hh ha hx y
  have hf := fraction S hn
  refine ⟨{out F S y}, ?_,by simpa using hz,fun G hg => ?_⟩
  · constructor
    · intro G hg
      rw [mem_singleton.mp hg]
      exact shape_size (out_width F S y) hD hf.2 hb
    · exact fun G hg => by rw [mem_singleton.mp hg,he]
    · exact fun x hx => ⟨_,mem_singleton_self _,he.symm ▸ hx⟩
    · exact fun _ hf _ hg _ _ _ => (mem_singleton.mp hf).trans (mem_singleton.mp hg).symm
  rw [mem_singleton.mp hg]
  exact ⟨_,hf,hb⟩

end
end Flagship.Binary.Paper
