import BlockPack

/-!
# Simultaneous discounts for signed prime implicants
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

variable {ι : Type*} {I : Finset ι} {L : ι → Screen (Lit V) k}
variable {G' A' : Graph (Lit V)} {b' : Finset (Lit V) → ℝ}

theorem packed_max (hk : 0 < k) (hd : separateSites L I)
    (hw : ∀ i ∈ I, (L i).support ⊆ literals W) (hr : ∀ E ∈ G', E.card ≤ k)
    (ha : ready G' (literals W) A') (hc : ∀ R ∈ A', coherent R) (hb : ∀ R, 0 ≤ b' R)
    (ht : ∀ R ∈ A', ∀ i ∈ I, (L i).accepts R) :
    (∏ i ∈ I, gain k (L i).loss) * (∑ R ∈ A', scalar k ^ R.card * b' R) ≤
      mean W (fun _ => 1/2) (fun Y => peak A' b' (truth W Y)) := by
  have hg : majorizes A' (literals W) b' (peak A' b') :=
    ⟨fun _ _ => peak_nn ..,fun _ _ _ h hh => below h hh _⟩
  have h := packed hk hd hw hr ha hb hg ht
  simp only [mass,product,prod_const] at h
  have hp : Valid (V:=V) (fun _ => 1/2) := fun _ => by norm_num
  have hs := compare_literals hp (opposite_peak hc b') W
  rw [fair_bias] at hs
  exact h.trans hs

theorem packed_primes (hk : 0 < k) (hd : separateSites L I)
    (hw : ∀ i ∈ I, (L i).support ⊆ literals W) (hr : ∀ E ∈ G', E.card ≤ k)
    (hc : ∀ E ∈ G', coherent E)
    (ht : ∀ R ∈ primes G' W, ∀ i ∈ I, (L i).accepts R) :
    (∏ i ∈ I, gain k (L i).loss) * (∑ R ∈ primes G' W, scalar k ^ R.card) ≤
      (countSat G' W:ℝ)/2^W.card := by
  have ha := prime_ready hc W
  have hp : Valid (V:=V) (fun _ => 1/2) := fun _ => by norm_num
  have h := packed_max hk hd hw hr ha (fun R hr => (mem_filter.mp hr).2.1)
    (b':=fun _ => 1) (fun _ => zero_le_one) ht
  simp only [mul_one] at h
  rw [←proportion]
  exact h.trans (Rounding.compare hp fun Y _ => pays_sat ha Y)

end Stability

end
end Flagship.Containers.Routing.Transversal
