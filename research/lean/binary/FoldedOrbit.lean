import FoldedMessage

/-!
# Reading a short coefficient vector from a Frobenius orbit
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

variable {E : Type*} [Field E] [Algebra (ZMod p) E] [CharP E p] {β : E}

def value (β : E) (f : Vec p d) := (form f).eval₂ (algebraMap (ZMod p) E) β

omit [CharP E p] in
theorem prime_fixed (x : ZMod p) : (algebraMap (ZMod p) E x) ^ p = algebraMap (ZMod p) E x := by
  rw [← map_pow,ZMod.pow_card]

theorem conjugate (β : E) (f : Vec p d) :
    (value β f)^p = value (β^p) f := by
  let ι := algebraMap (ZMod p) E
  let σ := frobenius E p
  have he : σ.comp ι = ι := RingHom.ext (fun x => prime_fixed x)
  change σ ((form f).eval₂ ι β) = (form f).eval₂ ι (σ β)
  rw [eval₂_eq_eval_map,←Polynomial.eval₂_hom,eval₂_map,he]

theorem orbit_formula (hg : β^(p-1) = algebraMap (ZMod p) E γ) (f : Vec p d) (j : ℕ) :
    value β f ^ p^j = value (algebraMap (ZMod p) E (γ^j) * β) f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hβ : β^p = algebraMap (ZMod p) E γ * β :=
      calc
        _ = β^(p-1+1) := by rw [Nat.sub_add_cancel hp]
        _ = _ := by rw [pow_succ,hg]
    rw [pow_succ, pow_mul, ih, conjugate, mul_pow, prime_fixed,hβ,pow_succ,map_mul,mul_assoc]

theorem orbit_injective (ha : IsPrimitiveRoot γ (p-1))
    (hg : β^(p-1) = algebraMap (ZMod p) E γ) (hd : d < p-1) :
    Injective (value β (p:=p) (d:=d)) := by
  have hp : p.Prime := Fact.out
  have h0 : β ≠ 0 := by
    rintro rfl
    have hn := ha.ne_zero (by omega)
    rw [zero_pow (by omega : p-1 ≠ 0)] at hg
    exact ((_root_.map_ne_zero (algebraMap (ZMod p) E)).mpr hn) hg.symm
  let z := fun j : Fin (p-1) => algebraMap (ZMod p) E (γ^j.val) * β
  have hz : Injective z := fun u v he => Fin.ext (ha.pow_inj u.isLt v.isLt
    ((algebraMap (ZMod p) E).injective (mul_right_cancel₀ h0 he)))
  intro f g h
  have he : (form f - form g).map (algebraMap (ZMod p) E) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hz
    · intro j
      rw [Polynomial.map_sub,eval_sub,eval_map,eval_map,sub_eq_zero]
      exact (orbit_formula hg f j.val).symm.trans ((congrArg (fun a : E => a ^ p^j.val) h).trans
        (orbit_formula hg g j.val))
    rw [Fintype.card_fin]
    exact natDegree_map_le.trans_lt ((natDegree_sub_le _ _).trans_lt
      ((max_le (form_degree f) (form_degree g)).trans_lt (by omega)))
  exact form_injective (sub_eq_zero.mp ((Polynomial.map_injective _
    (algebraMap (ZMod p) E).injective) (he.trans (Polynomial.map_zero _).symm)))

end
end Flagship.Folded
