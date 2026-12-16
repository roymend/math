import TensorFrontier.EdgeGather

/-!
# Emitting one row and marking its record as processed
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness.Rows.Rule

variable {I H M R B : Type} (P : Rule M R B) (head : H → B) (label : I → M)

def ordinary (m : M) (r : R) (e : I → Pair) (l : List I) :=
  l.flatMap fun i => P.emit m r (label i) (e i) false

def copyBits (x : I) (cols : List (Col I)) := cols.flatMap fun f => P.digit (f x)

def output (x : I) (pre post : List I) (cols : List (Col I)) :=
  let e := fun i => agree x i cols
  let r := P.result x cols pre post
  P.ordinary label (label x) r e pre ++ P.emit (label x) r (label x) (e x) true ++
    P.copyBits x cols ++ P.ordinary label (label x) r e post ++ P.finish

theorem copy (m : M) (r : R) (x : I) (cols : List (Col I)) :
    (P.sweeper head).scan (.write m r false true) (digits x false cols) =
      (.write m r false true,digits x false cols,P.copyBits x cols) := by
  induction cols with
  | nil => rfl
  | cons f l ih =>
    exact P.cons head (q := .write m r false true) (a := .bit (f x) false)
      (b := .bit (f x) false) (u := P.digit (f x)) rfl ih

theorem skip_bits (m : M) (r : R) (past : Bool) (i : I) (cols : List (Col I)) :
    (P.sweeper head).scan (.write m r past false) (digits i false cols) =
      (.write m r past false,digits i false cols,[]) := by
  apply P.idle
  intro c h
  obtain ⟨f,-,rfl⟩ := List.mem_map.mp h
  rfl

theorem write_all (m : M) (r : R) (past : Bool) (cols : List (Col I))
    (e : I → Pair) (l : List I) :
    (P.sweeper head).scan (.write m r past false) (group label past cols [] e l) =
      (.write m r past false,group label past cols [] (fun _ => ok) l,
        P.ordinary label m r e l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h := (P.sweeper head).join (P.skip_bits head m r past i cols) ih
    have a : P.act (.write m r past false) (.mark (label i) past (e i)) =
        (.write m r past false,.mark (label i) past ok,P.emit m r (label i) (e i) false) := by
      cases past <;> rfl
    rw [group_cons,group_cons label past cols [] (fun _ => ok) i l]
    simpa only [ordinary,List.flatMap_cons,List.cons_append,List.nil_append,digits,List.map_nil,
      List.append_nil] using P.cons head a h

theorem write_tail (m : M) (r : R) (cols : List (Col I)) (e : I → Pair) (l : List I) :
    ∃ b, (P.sweeper head).scan (.write m r false true) (group label false cols [] e l) =
      (.write m r false b,group label false cols [] (fun _ => ok) l,
        P.ordinary label m r e l) := by
  cases l with
  | nil => exact ⟨true,rfl⟩
  | cons i l => exact ⟨false,P.write_all head label m r false cols e (i::l)⟩

theorem write (x : I) (pre post : List I) (cols : List (Col I)) :
    let m := label x
    let r := P.result x cols pre post
    ∃ b w, (P.sweeper head).scan (.write m r true false) (ready label x cols pre post) =
      (.write m r false b,start label cols (pre ++ [x]) post,w) ∧
        P.output label x pre post cols = w ++ P.finish := by
  let e := fun i => agree x i cols
  let r := P.result x cols pre post
  obtain ⟨b,t⟩ := P.write_tail head label (label x) r cols e post
  have h := (P.sweeper head).join (P.copy head (label x) r x cols) t
  have g := P.cons head (q := .write (label x) r true false)
    (a := .mark (label x) false (e x)) (b := .mark (label x) true ok)
    (u := P.emit (label x) r (label x) (e x) true) rfl h
  have f := (P.sweeper head).join (P.write_all head label (label x) r true cols e pre) g
  refine ⟨b,P.ordinary label (label x) r e pre ++ P.emit (label x) r (label x) (e x) true ++
    P.copyBits x cols ++ P.ordinary label (label x) r e post,?_,rfl⟩
  · simpa only [ready,start,group,digits,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.map_nil,List.cons_append,List.append_nil,List.append_assoc,e,r] using f

end TensorFrontier.Cubic.Hardness.Rows.Rule
