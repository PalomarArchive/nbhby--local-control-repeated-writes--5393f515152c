module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

section
namespace LocalWords
-- A contains all static translations. G specifies the available Boolean tests.
variable {B : Type*}
abbrev W (B : Type*) := B → ℤ
abbrev Action (B : Type*) := B → ℤ → ℤ
def shift (f : W B) : Action B := fun b x => x + f b
def sign (g : B → Bool) (b : B) : ℤ := 1 - 2*(g b).toNat
def turn (g : B → Bool) : Action B := fun b x => sign g b*x
def serial (F H : Action B) : Action B := fun b x => H b (F b x)
def twice (f : W B) (g : B → Bool) : W B := fun b => 2*f b*(g b).toNat

inductive Program (A : AddSubgroup (W B)) (G : Set (B → Bool)) : Action B → Prop
  | T {f} : f ∈ A → Program A G (shift f)
  | R {g} : g ∈ G → Program A G (turn g)
  | cat {F H} : Program A G F → Program A G H → Program A G (serial F H)

inductive Span (A : AddSubgroup (W B)) (G : Set (B → Bool)) : W B → Prop
  | base {f} : f ∈ A → Span A G f
  | add {f h} : Span A G f → Span A G h → Span A G (f+h)
  | neg {f} : Span A G f → Span A G (-f)
  | scale {f g} : Span A G f → g ∈ G → Span A G (twice f g)

variable {A : AddSubgroup (W B)} {G : Set (B → Bool)} {F : Action B} {f : W B}

theorem four (f : W B) (g : B → Bool) :
    serial (serial (serial (shift f) (turn g)) (shift (-f))) (turn g) =
      shift (twice f g) := by
  funext b x
  simp only [serial,shift,turn,sign,twice,Pi.neg_apply]
  cases g b <;> simp
  ring

theorem shear (x y t a : ℤ) :
    let x' := x+t
    let y' := y+a*x'
    let x'' := x'-t
    (x'',y'-a*x'') = (x,y+a*t) := by
  dsimp
  congr 1 <;> ring

theorem invariant (h : Program A G F) (hf : Span A G f) :
    Span A G (fun b => F b (f b)) := by
  induction h generalizing f with
  | T ha => exact .add hf (.base ha)
  | @R g hg =>
    have he : (fun b => turn g b (f b)) = f + -(twice f g) := by
      funext b
      simp only [Pi.add_apply,Pi.neg_apply,turn,twice,sign]
      ring
    rw [he]
    exact .add hf (.neg (.scale hf hg))
  | cat _ _ ih jh => exact jh (ih hf)

lemma combine {a b : W B} (ha : Program A G (shift a)) (hb : Program A G (shift b)) :
    Program A G (shift (a+b)) := by
  have he : shift (a+b) = serial (shift a) (shift b) := by
    funext _ _
    simp [shift,serial,add_assoc]
  rw [he]
  exact .cat ha hb

lemma implement (h : Span A G f) :
    Program A G (shift f) ∧ Program A G (shift (-f)) := by
  induction h with
  | base ha => exact ⟨.T ha,.T (A.neg_mem ha)⟩
  | add _ _ ih jh =>
    rw [neg_add]
    exact ⟨combine ih.1 jh.1,combine ih.2 jh.2⟩
  | neg _ ih => rw [neg_neg]; exact ih.symm
  | @scale a g _ hg ih =>
    have ha : -twice a g = twice (-a) g := by
      funext b
      simp [twice]
    rw [ha,← four,← four,neg_neg]
    exact ⟨.cat (.cat (.cat ih.1 (.R hg)) ih.2) (.R hg),
      .cat (.cat (.cat ih.2 (.R hg)) ih.1) (.R hg)⟩

theorem closure : Program A G (shift f) ↔ Span A G f := by
  constructor
  · intro h
    simpa [shift] using invariant h (Span.base (A.zero_mem))
  · exact fun h => (implement h).1
end LocalWords
end

section
namespace Six
open LocalWords Finset
abbrev Bit := ZMod 2
abbrev Pair := Bit × Bit
abbrev Triple := Bit × Bit × Bit
abbrev B := Triple × Triple
abbrev L := B →+ Pair
abbrev P := B →+ Bit

-- One read head may simultaneously inspect any two registered linear bits.
inductive Static : W B → Prop
  | read (l : L) (a : Pair → ℤ) : Static (fun b => a (l b))
  | add {f h} : Static f → Static h → Static (f+h)
  | neg {f} : Static f → Static (-f)
def A : AddSubgroup (W B) where
  carrier := {f | Static f}
  add_mem' := Static.add
  neg_mem' := Static.neg
  zero_mem' := Static.read 0 (fun _ => 0)
def G : Set (B → Bool) := {g | ∃ l : L, ∃ a : Pair → Bool, g = fun b => a (l b)}

theorem fibers {Y : Type} [AddGroup Y] [Fintype Y] [DecidableEq Y]
    (l : B →+ Y) (a : Y → ℤ) (d : ℕ) (hd : d * Nat.card Y = 64) :
    (d:ℤ) ∣ ∑ b, a (l b) := by
  classical
  have hk := AddSubgroup.card_ker_mul_card_range l
  have hc : Nat.card B = 64 := by norm_num [B,Triple,Bit,Nat.card_prod,Nat.card_zmod]
  have hm : d ∣ Nat.card l.ker := by
    apply Nat.dvd_of_mul_dvd_mul_left (k:=Nat.card Y) Nat.card_pos
    rw [mul_comm _ d,hd,← hc,← hk,mul_comm (Nat.card Y)]
    exact Nat.mul_dvd_mul_left _ ⟨l.range.index,l.range.card_mul_index.symm⟩
  rw [← sum_fiberwise univ l (fun b => a (l b))]
  apply dvd_sum
  intro y _
  by_cases hy : y ∈ Set.range l
  · have he := AddMonoidHom.card_fiber_eq_of_mem_range l hy (show 0 ∈ Set.range l from ⟨0,map_zero _⟩)
    have he' : #{b | l b = 0} = Nat.card l.ker := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype (fun b => l b = 0)).symm
    rw [sum_congr rfl (g:=fun _ => a y) (fun b hb => congrArg a (mem_filter.mp hb).2),
      sum_const,nsmul_eq_mul,he,he']
    exact dvd_mul_of_dvd_left (by exact_mod_cast hm) _
  · have hz : (univ.filter fun b => l b = y) = (∅ : Finset B) := by
      ext b
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun h => hy ⟨b,h⟩
    rw [hz,sum_empty]
    exact dvd_zero _

theorem static_total {f : W B} (h : Static f) : (16:ℤ) ∣ ∑ b, f b := by
  induction h with
  | read l a => exact fibers l a 16 (by norm_num [Pair,Bit,Nat.card_prod,Nat.card_zmod])
  | add _ _ ih jh => simp only [Pi.add_apply,sum_add_distrib]; exact dvd_add ih jh
  | neg _ ih => simpa using ih

theorem paired {f : W B} (h : Static f) {g} (hg : g ∈ G) :
    (4:ℤ) ∣ ∑ b, f b * ((g b).toNat:ℤ) := by
  obtain ⟨m,c,rfl⟩ := hg
  induction h with
  | read l a =>
    exact fibers (l.prod m) (fun z => a z.1 * ((c z.2).toNat:ℤ)) 4
      (by norm_num [Pair,Bit,Nat.card_prod,Nat.card_zmod])
  | add _ _ ih jh => simp only [Pi.add_apply,add_mul,sum_add_distrib]; exact dvd_add ih jh
  | neg _ ih => simpa [neg_mul] using ih

theorem flip_total {f : W B} (h : Span A G f) :
    (4:ℤ) ∣ ∑ b, f b ∧ ∀ g ∈ G, (2:ℤ) ∣ ∑ b, f b * ((g b).toNat:ℤ) := by
  induction h with
  | base h => exact ⟨dvd_trans (by norm_num : (4:ℤ) ∣ 16) (static_total h),
      fun _ hg => dvd_trans (by norm_num : (2:ℤ) ∣ 4) (paired h hg)⟩
  | neg _ ih =>
    constructor
    · simpa using ih.1
    · intro g hg; simpa [neg_mul] using ih.2 g hg
  | add _ _ ih jh =>
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    exact ⟨dvd_add ih.1 jh.1,fun g hg => dvd_add (ih.2 g hg) (jh.2 g hg)⟩
  | @scale f g _ hg ih =>
    constructor
    · simp only [twice,mul_assoc,← mul_sum]
      exact mul_dvd_mul_left 2 (ih.2 g hg)
    · intro j _
      apply dvd_sum
      intro b _
      simp only [twice,mul_assoc]
      exact dvd_mul_right _ _

def t : B := ((1,1,1),(1,1,1))
def requested (k : ℤ) : W B := fun b => if b=t then k else 0
theorem lower (k : ℤ) :
    (requested k ∈ A → (16:ℤ) ∣ k) ∧
    (Program A G (shift (requested k)) → (4:ℤ) ∣ k) := by
  constructor
  · intro h; simpa [requested] using static_total h
  · intro h; simpa [requested] using (flip_total (closure.mp h)).1
end Six
end

section
namespace Six
open LocalWords
def bit (x : Bit) : ℤ := if x=1 then 1 else 0
def hit (x : Triple) : ℤ := if x=(1,1,1) then 1 else 0

inductive One : W B → Prop
  | read (p : P) : One (fun b => bit (p b))
  | add {f h} : One f → One h → One (f+h)
  | sub {f h} : One f → One h → One (f-h)

lemma product {f h} (hf : One f) (hh : One h) : f*h ∈ A := by
  induction hf with
  | read p =>
    induction hh with
    | read q => exact Static.read (p.prod q) (fun a => bit a.1 * bit a.2)
    | add _ _ ih jh => rw [mul_add]; exact A.add_mem ih jh
    | sub _ _ ih jh => rw [mul_sub]; exact A.sub_mem ih jh
  | add _ _ ih jh => rw [add_mul]; exact A.add_mem ih jh
  | sub _ _ ih jh => rw [sub_mul]; exact A.sub_mem ih jh

lemma triple_id : ∀ a b c : Bit, 4*hit (a,b,c) =
    bit a + bit b + bit c - bit (a+b) - bit (b+c) - bit (a+c) + bit (a+b+c) := by
  decide

lemma triple (l : B →+ Triple) : One (fun b => 4*hit (l b)) := by
  let x : P := (AddMonoidHom.fst _ _).comp l
  let y : P := (AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp l)
  let z : P := (AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp l)
  let e := fun p : P => fun b => bit (p b)
  have he : (fun b => 4*hit (l b)) =
      e x + e y + e z - e (x+y) - e (y+z) - e (x+z) + e (x+y+z) := by
    funext b
    exact triple_id (x b) (y b) (z b)
  rw [he]
  exact .add (.sub (.sub (.sub (.add (.add (.read x) (.read y)) (.read z))
    (.read (x+y))) (.read (y+z))) (.read (x+z))) (.read (x+y+z))

theorem sixteen : requested 16 ∈ A := by
  have h := product (triple (AddMonoidHom.fst Triple Triple))
    (triple (AddMonoidHom.snd Triple Triple))
  have he : requested 16 = (fun b : B => 4*hit b.1) * (fun b : B => 4*hit b.2) := by
    funext b
    rcases b with ⟨x,y⟩
    by_cases hx : x = (1,1,1)
    · by_cases hy : y = (1,1,1) <;> simp [requested,t,hit,hx,hy]
    · simp [requested,t,hit,hx]
  rw [he]
  exact h

def x₁ : P := (AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)
def x₂ : P := (AddMonoidHom.fst _ _).comp
  ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _))
def x₃ : P := (AddMonoidHom.snd _ _).comp
  ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _))
def x₄ : P := (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
def x₅ : P := (AddMonoidHom.fst _ _).comp
  ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))
def x₆ : P := (AddMonoidHom.snd _ _).comp
  ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))
def pair (l : L) : B → Bool := fun b => decide (l b = (1,1))
def num (g : B → Bool) : W B := fun b => (g b).toNat

lemma available (l : L) : pair l ∈ G ∧ num (pair l) ∈ A :=
  ⟨⟨l,fun z => decide (z = (1,1)),rfl⟩,Static.read l (fun z => (decide (z = (1,1))).toNat)⟩

def a := pair (x₁.prod x₂)
def c := pair (x₃.prod x₄)
def e := pair (x₅.prod x₆)

lemma factor (k : ℤ) : requested k = fun b => k*num a b*num c b*num e b := by
  funext b
  rcases b with ⟨⟨x,y,z⟩,u,v,w⟩
  change (if ((x,y,z),(u,v,w)) = t then k else 0) =
    k*((decide ((x,y) = ((1:Bit),1))).toNat:ℤ)*
      ((decide ((z,u) = ((1:Bit),1))).toNat:ℤ)*((decide ((v,w) = ((1:Bit),1))).toNat:ℤ)
  simp only [t,Prod.mk.injEq]
  by_cases h : (x=1 ∧ y=1) ∧ (z=1 ∧ u=1) ∧ (v=1 ∧ w=1)
  · obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩ := h
    simp
  · have hh : ¬ ((x=1 ∧ y=1 ∧ z=1) ∧ u=1 ∧ v=1 ∧ w=1) := by tauto
    rw [ite_eq_right hh]
    by_cases h₁ : x=1 ∧ y=1
    · by_cases h₂ : z=1 ∧ u=1
      · have h₃ : ¬(v=1 ∧ w=1) := fun t' => h ⟨h₁,h₂,t'⟩
        simp [h₃]
      · simp [h₂]
    · simp [h₁]

theorem four_flips : Program A G (shift (requested 4)) := by
  have he : requested 4 = twice (twice (num a) c) e := by
    rw [factor]
    funext b
    unfold twice num
    ring
  rw [he,closure]
  exact .scale (.scale (.base (available (x₁.prod x₂)).2)
    (available (x₃.prod x₄)).1) (available (x₅.prod x₆)).1
end Six
end

section
namespace Six
open LocalWords

abbrev Op := B → ℤ → ℤ → ℤ × ℤ
def left (f : W B) : Op := fun b x y => (x+f b,y)
def right (f : W B) : Op := fun b x y => (x,y+f b)
def toRight (g : B → Bool) (k : ℤ) : Op := fun b x y => (x,y+k*num g b*x)
def toLeft (g : B → Bool) (k : ℤ) : Op := fun b x y => (x+k*num g b*y,y)
def chain (F H : Op) : Op := fun b x y => H b (F b x y).1 (F b x y).2

inductive Dual : Op → Prop
  | T {f} : f ∈ A → Dual (left f)
  | U {f} : f ∈ A → Dual (right f)
  | S {g k} : g ∈ G → (k=1 ∨ k= -1) → Dual (toRight g k)
  | R {g k} : g ∈ G → (k=1 ∨ k= -1) → Dual (toLeft g k)
  | join {F H} : Dual F → Dual H → Dual (chain F H)

lemma right_step {f : W B} {g : B → Bool} (hp : Dual (left f)) (hm : Dual (left (-f)))
    (hg : g ∈ G) : Dual (right (f*num g)) := by
  have he : right (f*num g) = chain (chain (chain (left f) (toRight g 1))
      (left (-f))) (toRight g (-1)) := by
    funext b x y
    simp [right,chain,left,toRight]
    ring
  rw [he]
  exact .join (.join (.join hp (.S hg (.inl rfl))) hm) (.S hg (.inr rfl))

lemma left_step {f : W B} {g : B → Bool} (hp : Dual (right f)) (hm : Dual (right (-f)))
    (hg : g ∈ G) : Dual (left (f*num g)) := by
  have he : left (f*num g) = chain (chain (chain (right f) (toLeft g 1))
      (right (-f))) (toLeft g (-1)) := by
    funext b x y
    simp [right,chain,left,toLeft]
    ring
  rw [he]
  exact .join (.join (.join hp (.R hg (.inl rfl))) hm) (.R hg (.inr rfl))

theorem one : Dual (left (requested 1)) := by
  have ha : num a ∈ A := (available (x₁.prod x₂)).2
  have hc : c ∈ G := (available (x₃.prod x₄)).1
  have he : e ∈ G := (available (x₅.prod x₆)).1
  have hb : requested 1 = num a * num c * num e := by
    rw [factor]
    funext b
    simp
  rw [hb]
  apply left_step (right_step (.T ha) (.T (A.neg_mem ha)) hc) _ he
  rw [← neg_mul]
  exact right_step (.T (A.neg_mem ha)) (by rw [neg_neg]; exact .T ha) hc

theorem least_multipliers :
    IsLeast {k : ℤ | 0 < k ∧ requested k ∈ A} 16 ∧
    IsLeast {k : ℤ | 0 < k ∧ Program A G (shift (requested k))} 4 ∧
    IsLeast {k : ℤ | 0 < k ∧ Dual (left (requested k))} 1 := by
  refine ⟨⟨⟨by norm_num,sixteen⟩,?_⟩,⟨⟨by norm_num,four_flips⟩,?_⟩,⟨⟨by norm_num,one⟩,?_⟩⟩
  · rintro k ⟨hk,h⟩
    exact Int.le_of_dvd hk ((lower k).1 h)
  · rintro k ⟨hk,h⟩
    exact Int.le_of_dvd hk ((lower k).2 h)
  · rintro k ⟨hk,_⟩
    exact hk
end Six
end
