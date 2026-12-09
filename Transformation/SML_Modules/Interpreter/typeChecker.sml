(* =========================================================================================================== *)
structure TypeChecker =
struct

open Model;
open CONCRETE_REPRESENTATION;

(* =========================================================================================================== *)
(*
    Here is where your typeCheck and typeOf definitions go. The primary challenge here is to translate the parse 
    expression notation we used in M2 to the actual SML tree patterns used in the TL System. See the comments in
    the semantics.sml file for a more detailed discussion on this topic. 
*)

(* can comment out type check and do semantics first, or vice versa*)

 fun typeCheck( itree(inode("program",_), [ stmt_list ] ), m) = m
  | typeCheck( itree(inode(x_root,_), children),_) = raise General.Fail("\n\nIn typeCheck root = " ^ x_root ^ "\n\n")
  | typeCheck _ = raise Fail("Error in Model.typeCheck - this should never occur")


(* For <expr> and its 2 rules *)

fun typeOf (itree(inode("expr", _),
                 [expr1, itree(inode("or", _), []), andExpr1]), m0) =
    let
        val t1 = typeOf(expr1, m0)
        val t2 = typeOf(andExpr1, m0)
    in
        if t1 = BOOL andalso t2 = BOOL then BOOL
        else ERROR
    end

  | typeOf (itree(inode("expr", _), [andExpr1]), m0) = typeOf(andExpr1, m0)
  
(* For <andExpr> and its 2 rules *)

  | typeOf (itree(inode("andExpr", _),
                 [andExpr1, itree(inode("and", _), []), eqExpr1]), m0) =
    let
        val t1 = typeOf(andExpr1, m0)
        val t2 = typeOf(eqExpr1, m0)
    in
        if t1 = BOOL andalso t2 = BOOL then BOOL
        else ERROR
    end

  | typeOf (itree(inode("andExpr", _), [eqExpr1]), m0) = typeOf(eqExpr1, m0)
  
  (* For <eqExpr> and its 3 rules *)

  | typeOf (itree(inode("eqExpr", _),
                 [eqExpr1, itree(inode("=", _), []), relExpr1]), m0) =
    let
        val t1 = typeOf(eqExpr1, m0)
        val t2 = typeOf(relExpr1, m0)
    in
        if t1 = t2 andalso t1 <> ERROR then BOOL
        else ERROR
    end

  | typeOf (itree(inode("eqExpr", _),
                 [eqExpr1, itree(inode("!=", _), []), relExpr1]), m0) =
    let
        val t1 = typeOf(eqExpr1, m0)
        val t2 = typeOf(relExpr1, m0)
    in
        if t1 = t2 andalso t1 <> ERROR then BOOL
        else ERROR
    end

  | typeOf (itree(inode("eqExpr", _), [relExpr1]), m0) = typeOf(relExpr1, m0)
  
  (* For <relExpr> and its 3 rules *)

  | typeOf (itree(inode("relExpr", _),
                 [addExpr1, itree(inode("<", _), []), addExpr2]), m0) =
    let
        val t1 = typeOf(addExpr1, m0)
        val t2 = typeOf(addExpr2, m0)
    in
        if t1 = INT andalso t2 = INT then BOOL
        else ERROR
    end

  | typeOf (itree(inode("relExpr", _),
                 [addExpr1, itree(inode(">", _), []), addExpr2]), m0) =
    let
        val t1 = typeOf(addExpr1, m0)
        val t2 = typeOf(addExpr2, m0)
    in
        if t1 = INT andalso t2 = INT then BOOL
        else ERROR
    end

  | typeOf (itree(inode("relExpr", _), [addExpr1]), m0) = typeOf(addExpr1, m0)
  
  (* For <addExpr> and its 3 rules *)

  | typeOf (itree(inode("addExpr", _),
                 [addExpr1, itree(inode("+", _), []), mulExpr1]), m0) =
    let
        val t1 = typeOf(addExpr1, m0)
        val t2 = typeOf(mulExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("addExpr", _),
                 [addExpr1, itree(inode("-", _), []), mulExpr1]), m0) =
    let
        val t1 = typeOf(addExpr1, m0)
        val t2 = typeOf(mulExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("addExpr", _), [mulExpr1]), m0) = typeOf(mulExpr1, m0)
  
  (* For <mulExpr> and its 4 rules *)

  | typeOf (itree(inode("mulExpr", _),
                 [mulExpr1, itree(inode("*", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(mulExpr1, m0)
        val t2 = typeOf(unaryExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("mulExpr", _),
                 [mulExpr1, itree(inode("div", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(mulExpr1, m0)
        val t2 = typeOf(unaryExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("mulExpr", _),
                 [mulExpr1, itree(inode("mod", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(mulExpr1, m0)
        val t2 = typeOf(unaryExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("mulExpr", _), [unaryExpr1]), m0) = typeOf(unaryExpr1, m0)
  
  (* For <unaryExpr> and its 3 rules *)

  | typeOf (itree(inode("unaryExpr", _),
                 [itree(inode("-", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(unaryExpr1, m0)
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("unaryExpr", _),
                 [itree(inode("not", _), []), unaryExpr1]), m0) =
    let
        val t1 = typeOf(unaryExpr1, m0)
    in
        if t1 = BOOL then BOOL
        else ERROR
    end

  | typeOf (itree(inode("unaryExpr", _), [powExpr1]), m0) = typeOf(powExpr1, m0)
  
  (* For <powExpr> and its 2 rules *)

  | typeOf (itree(inode("powExpr", _),
                 [primary1, itree(inode("^", _), []), powExpr1]), m0) =
    let
        val t1 = typeOf(primary1, m0)
        val t2 = typeOf(powExpr1, m0)
    in
        if t1 = INT andalso t2 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("powExpr", _), [primary1]), m0) = typeOf(primary1, m0)
  
  (* For <primary> and its 10 rules *)

  | typeOf (itree(inode("primary", _),
                 [itree(inode("integer", _), _)]), m0) = INT

  | typeOf (itree(inode("primary", _),
                 [itree(inode("true", _), [])]), m0) = BOOL

  | typeOf (itree(inode("primary", _),
                 [itree(inode("false", _), [])]), m0) = BOOL

  | typeOf (itree(inode("primary", _),
                 [id as itree(inode("id", _), _)]), m0) = getType(accessEnv(getLeaf(id), m0))

  | typeOf (itree(inode("primary", _),
                 [id, itree(inode("++", _), [])]), m0) =
    let
        val t1 = getType(accessEnv(getLeaf(id), m0))
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("primary", _),
                 [id, itree(inode("--", _), [])]), m0) =
    let
        val t1 = getType(accessEnv(getLeaf(id), m0))
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("primary", _),
                 [itree(inode("++", _), []), id]), m0) =
    let
        val t1 = getType(accessEnv(getLeaf(id), m0))
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("primary", _),
                 [itree(inode("--", _), []), id]), m0) =
    let
        val t1 = getType(accessEnv(getLeaf(id), m0))
    in
        if t1 = INT then INT
        else ERROR
    end

  | typeOf (itree(inode("primary", _),
                 [itree(inode("(", _), []),
                  expr1,
                  itree(inode(")", _), [])]), m0) = typeOf(expr1, m0)

  | typeOf (itree(inode("primary", _),
                 [itree(inode("|", _), []),
                  expr1,
                  itree(inode("|", _), [])]), m0) =
    let
        val t1 = typeOf(expr1, m0)
    in
        if t1 = INT then INT
        else ERROR
    end
    
  | typeOf( itree(inode(x_root,_), children),_) = raise General.Fail("\n\nIn typeOf root = " ^ x_root ^ "\n\n")

  | typeOf _ = raise Fail("Error in Model.typeOf - this should never occur");
(* =========================================================================================================== *)  
end (* struct *)
(* =========================================================================================================== *)








