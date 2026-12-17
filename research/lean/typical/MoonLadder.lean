import LadderAxioms

/-!
# A quantitative Moon–Moser recurrence on the sampled clique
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


def defect (j t : ℕ) (d : ℝ) := 42*bill j t^4*d
theorem defect_nn (j t : ℕ) (hd : 0 ≤ d) : 0 ≤ defect j t d := by
  unfold defect
  positivity

theorem ladder (hn : 0 < n) (hg : Uniform G 2) (ha : Uniform A j) (hne : A.Nonempty)
    (ha' : 0 ≤ a) (ha'' : a ≤ 1/2) (hd : 0 ≤ d)
    (hm : ∀ r, Mixed H A r t d) (hj : t ≤ j)
    (ht : 2*(2*u)+2 ≤ t) (hu' : 0 < u) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H (strike S G) 2 a B)) ≤ d)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : edgeRate G ≤ q*(1-vertexRate S)) :
    Ladder j (1-vertexRate S) q (defect j t d) (curve A (strike S G)) := by
  have hr := strike_rank hg S
  have hb : 9*bill j t^4*d ≤ defect j t d := by
    unfold defect
    gcongr
    norm_num
  have ht' : 2*u+2 ≤ t := by omega
  have hv := trace_test hn hr (by decide) ha ha' ha'' hd (hm 2) hj ht' hu hl
  have hv' : TraceTest A (strike S G) 2 j (defect j t d) :=
    fun i hi s hs F hf => (hv i hi s hs F hf).trans (add_le_add le_rfl hb)
  refine build_ladder hn ha hne (by omega) hg (defect_nn _ _ hd) hv' hq hq' hp ?_ ?_
  · intro i hi
    apply option_estimate (H:=H) ha hi
    exact (cross_bias hn hr (by decide) ha hi ha' ha'' hd (hm 2) hj ht' hu hl).trans hb
  intro i hi x hx hx'
  exact local_square hn hr (by decide) ha ha' ha'' hd hm hj ht hu' hu hl hi hx hx'

end
end Typical.Survival
