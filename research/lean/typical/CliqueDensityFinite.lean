import HeavyTail

/-!
# An adaptive edge-density theorem for one finite clique layer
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


def edgeError (j t : ℕ) (d : ℝ) := 5*(j:ℝ)^3*defect j t (4*bill j t*d)

theorem edge_finite (hn : 0 < n) (hf : Uniform F 2) (hA : Uniform A j) (hne : A.Nonempty)
    (ha : 0 < a) (ha' : a ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hd : 0 ≤ d)
    (hm : ∀ r, Mixed H A r t d) (hj : t ≤ j)
    (ht : 2*(2*u)+2 ≤ t) (hu' : 0 < u) (hu : a^u ≤ d)
    (hl : 16*(l:ℝ) ≤ a*j) (hl' : l ≤ t) (hp : b^l ≤ d)
    (hp' : 4*(edgeRate F*j) ≤ b*a) :
    envelope 1 (edgeRate F) j ≤ curve A F j + edgeError j t d := by
  obtain ⟨S,G,hg,hsh,hc,hw⟩ := clear_stars hn j hf
  have hz : 0 ≤ edgeRate G*j := by unfold edgeRate;positivity
  have hs : 0 ≤ vertexRate S := by unfold vertexRate;positivity
  have hd₀ : 8*vertexRate S ≤ edgeRate F*j := by linarith
  have hd₁ : edgeRate F*j ≤ a := by nlinarith
  let q := edgeRate F-4*vertexRate S/j
  have hq : Flatten j (edgeRate F) (vertexRate S) q :=
    ⟨by unfold edgeRate;positivity,hd₁.trans ha',hs,hd₀,rfl,by omega⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := hq.natural
  have hL := light_tail hn (by omega : 0 < j) hg hc
    (by linarith : vertexRate S ≤ a/2) ha hl hA hb hb' (by linarith) hd (hm 1) hj hl' hp
  have hD : d ≤ 4*bill j t*d := by linarith [mul_le_mul_of_nonneg_right (bill_one j t) hd]
  have hm' (r : ℕ) : Mixed H A r t (4*bill j t*d) := fun i hi G g z hz hg' =>
    (hm r i hi G g z hz hg').trans (mul_le_mul_of_nonneg_left hD hz)
  have Hs := ladder hn hg hA hne ha.le ha' (hd.trans hD) hm' hj ht hu' (hu.trans hD) hL
    h₁ (h₂.trans h₃) (hq.pays hw)
  apply (hq.smooth.trans (Hs.lower (defect_nn _ _ (hd.trans hD))
    (fun _ hi => (hq.limits hi).2) (le_refl j))).trans
  refine add_le_add (law_mono fun X _ => ?_) le_rfl
  by_cases h : Free (strike S G) X
  · rw [val,val,flag_yes h,flag_yes (hsh X h)]
  rw [val,flag_no h]
  exact flag_nn _

end
end Typical.Survival
