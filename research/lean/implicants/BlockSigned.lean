import BlockPrime
import BlockCouple

/-!
# Weighted prime implicants under the ordinary Boolean semantics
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

variable {L M K : Graph (Lit V)} {P' Q' R' : Finset (Lit V)}
variable {c' g' f' : Finset (Lit V) → ℝ}

def probSat (L : Graph (Lit V)) (W : Finset V) (p : V → ℝ) :=
  mean W p (fun Y => if Satisfies L (assign Y) then 1 else 0)

theorem signed_max (hp : Valid p) {q' : Lit V → ℝ} (hq : ∀ l, 0 ≤ q' l)
    (hh : feasible L (bias p) q') (ha : ready L (literals W) M)
    (hc : ∀ R ∈ M, coherent R) (hb : ∀ R, 0 ≤ c' R) :
    mass M q' c' ≤ mean W p (fun Y => peak M c' (truth W Y)) :=
  (maximum (valid_bias hp) hq hh ha hb).trans (compare_literals hp (opposite_peak hc c') W)

theorem pays_sat (ha : ready L (literals W) M) (Y : Finset V) :
    peak M (fun _ => 1) (truth W Y) ≤ if Satisfies L (assign Y) then 1 else 0 := by
  refine peak_le (by split <;> norm_num) ?_
  intro R hr hs
  have hx : agrees (assign Y) R := fun l hl => ((in_truth ..).mp (hs hl)).2
  rw [if_pos (hits_imply (ha _ hr).2.1 _ hx)]

theorem signed (hp : Valid p) {q' : Lit V → ℝ} (hq : ∀ l, 0 ≤ q' l)
    (hh : feasible L (bias p) q') (ha : ready L (literals W) M)
    (hc : ∀ R ∈ M, coherent R) :
    (∑ R ∈ M, product q' R) ≤ probSat L W p := by
  have hm := signed_max hp hq hh ha hc (c':=fun _ => 1) (fun _ => zero_le_one)
  simp only [mass,mul_one] at hm
  exact hm.trans (Rounding.compare hp fun Y _ => pays_sat ha Y)

theorem implicants (hp : Valid p) {q' : Lit V → ℝ} (hq : ∀ l, 0 ≤ q' l)
    (hh : feasible L (bias p) q') (hL : ∀ E ∈ L, coherent E) (W : Finset V) :
    (∑ R ∈ primes L W, product q' R) ≤ probSat L W p :=
  signed hp hq hh (prime_ready hL W) (fun _ hr => (mem_filter.mp hr).2.1)

end
end Flagship.Containers.Routing.Transversal
