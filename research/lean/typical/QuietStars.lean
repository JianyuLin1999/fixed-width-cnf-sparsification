import Flatten

/-!
# Trimming high degrees at a cost of eight units of normalized edge budget
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


def unpaid (F : Finset (Point n)) (S : Point n) :=
  F.filter (Disjoint S)

def degreeAt (G : Finset (Point n)) (v : Fin n) := (G.filter (v ∈ ·)).card

def cleared (j : ℕ) (G : Finset (Point n)) :=
  ∀ v, (degreeAt G v:ℝ)*j ≤ 2*(n:ℝ)

theorem discard_shields (S : Point n) (F : Finset (Point n)) :
    shields (strike S (unpaid F S)) F := by
  intro C h E he hu
  by_cases hd : Disjoint S E
  · exact h E (mem_union_right _ (mem_filter.mpr ⟨he,hd⟩)) hu
  obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hd
  exact h {v} (mem_union_left _ (mem_image_of_mem _ hv)) (singleton_subset_iff.mpr (hu hw))

theorem unpaid_size (F : Finset (Point n)) (S : Point n) (v : Fin n) :
    degreeAt (unpaid F S) v + (unpaid F (insert v S)).card = (unpaid F S).card := by
  have he : unpaid F (insert v S) = (unpaid F S).filter (fun E => v ∉ E) := by
    ext E
    simp only [unpaid,mem_filter,disjoint_insert_left]
    tauto
  rw [he,degreeAt]
  exact card_filter_add_card_filter_not _

theorem clear_stars (hn : 0 < n) (j : ℕ) (hf : Uniform F 2) :
    ∃ S G, Uniform G 2 ∧ shields (strike S G) F ∧ cleared j G ∧
      edgeRate G*j + 8*vertexRate S ≤ edgeRate F*j := by
  let f := fun S => (unpaid F S).card*j + 2*n*S.card
  obtain ⟨S,_,hs⟩ := exists_min_image univ f univ_nonempty
  have he := hs ∅ (mem_univ _)
  have hu : unpaid F ∅ = F := by simp [unpaid]
  unfold f at he
  rw [hu,card_empty,mul_zero,add_zero] at he
  refine ⟨S,unpaid F S,fun E he => hf E (mem_filter.mp he).1,discard_shields S F,?_,?_⟩
  · intro v
    have hl := hs (insert v S) (mem_univ _)
    have hu := Nat.mul_le_mul_left (2*n) (card_insert_le v S)
    have h := congrArg (· * j) (unpaid_size F S v)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add,Nat.mul_one] at hu
    unfold f at hl
    have : degreeAt (unpaid F S) v*j ≤ 2*n := by omega
    exact_mod_cast this
  have hz : ((unpaid F S).card:ℝ)*j+2*n*S.card ≤ (F.card:ℝ)*j := by exact_mod_cast he
  unfold edgeRate vertexRate
  field_simp
  linarith only [hz]

theorem degree_sum (hf : Uniform G 2) :
    ∑ v, (degreeAt G v:ℝ) = 2*G.card := by
  rw [← Nat.cast_sum]
  have he : ∑ v, degreeAt G v = 2*G.card := by
    simp only [degreeAt,card_filter]
    rw [sum_comm,mul_comm,←smul_eq_mul,←sum_const]
    refine sum_congr rfl fun E he => ?_
    rw [←card_filter]
    simpa using hf E he
  rw [he,Nat.cast_mul,Nat.cast_ofNat]

end
end Typical.Survival
