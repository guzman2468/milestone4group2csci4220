(* =========================================================================================================== *)
structure Semantics =
struct


(* This makes contents of the Model structure directly accessible (i.e., the prefix "Model." is not needed. *)            
open Model; 
            
(* This makes the internal representation of parse trees directly accessible. *)            
open CONCRETE_REPRESENTATION;

(* The following tree structure, defined in the CONCERETE_REPRESENTATION structure, is used in the TL System:

    datatype NODE_INFO = info of { id : IntInf.int, line : int * int , column : int * int, label : string };
    datatype INODE = inode of string * NODE_INFO
                     | ...  
                                                            
    datatype ITREE = itree of INODE * ITREE list;
*)


(* =========================================================================================================== *)
(* Here is where you add the M and E (as well as any other) definitions you developed in M2. The primary challenge here
   is to translate the parse expression notation we used in M2 to the actual SML tree patterns used in the TL System. 
   
   Example:
   
   M1: <stmtList> ::= <stmt> ";" <stmList>
   
   M2: M( [[ stmt_1 ; stmtList_1 ]], m) = M(stmtList_1, M(stmt_1,m))
    
   M4: 
        M( itree(inode("stmtList",_),
                    [
                        stmt,       (* this is a regular variable in SML and has no other special meaning *)
                        semiColon,  (* this is a regular variable in SML and has no other special meaning *)
                        stmtList    (* this is a regular variable in SML and has no other special meaning *) 
                    ]
                ),
           m
           
        ) = M( stmtList, M(stmt, m) )  
        
        
        Note that the above M4 implementation will match ANY tree whose root is "stmtList" having three children.
        Such matches can be further constrained by explicitly exposing more of the tree structure.
        
        M( itree(inode("stmtList",_),
                    [
                        stmt,                       (* this is a regular variable in SML and has no other special meaning *)
                        itree(inode(";",_), [] ),   (* A semi-colon is a leaf node. All leaf nodes have an empty children list. *)
                        
                        stmtList                    (* this is a regular variable in SML and has no other special meaning *) 
                    ]
                ),
           m
           
        ) = M( stmtList, M(stmt, m) )  
        
        Note that the above M4 implementation will match ANY tree satisifying the following constraints:
            (1) the root is "stmtList"
            (2) the root has three children
            (3) the second child is a semi-colon   
*)

(* =========================================================================================================== *)
(* Helper functions                                                                                            *)
(* =========================================================================================================== *)

(* The store holds denotable values (Integer v or Boolean b). These take the int or bool back out.
   After the type checker passes, the wrong case can never happen. *)
fun toInt (Integer v) = v
  | toInt (Boolean _) = error "\nError: expected an integer value\n"

fun toBool (Boolean b) = b
  | toBool (Integer _) = error "\nError: expected a Boolean value\n"

(* exp(base, power) computes base ^ power for a power of 0 or more (lecture: Denotational Semantics for
   Arithmetic Expressions, operations like exponent can be implemented in our semantic language) *)
fun exp (base, 0) = 1
  | exp (base, power) =
        if power < 0 then error "\nError: negative exponent\n"
        else base * exp(base, power - 1)

(* T maps the type keywords int and bool to INT and BOOL (Milestone 2, section 2.3) *)
fun T( itree(inode("type",_), [ itree(inode("int",_), []) ]) )  = INT
  | T( itree(inode("type",_), [ itree(inode("bool",_), []) ]) ) = BOOL
  | T _ = raise Fail("Error in Semantics.T - this should never occur")


(* =========================================================================================================== *)
(* E' : parse_expression * model -> denotable_value * model                                                   *)
(* The model is returned because ++ and -- have side effects (lecture: Denotational Semantics for Arithmetic   *)
(* Expressions). Operands are always evaluated left to right, m0 -> m1 -> m2.                                  *)
(* =========================================================================================================== *)

(* For <expr> and its 2 rules. "or" is short-circuited: if the left side is true the right side is not
   evaluated (professor's M2 solution and feedback, lecture: Parameter Passing and Evaluation, and the
   rule "true orelse t -> true" from the SOS lecture) *)
fun E'( itree(inode("expr",_), [ expr1, itree(inode("or",_), []), andExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( expr1, m0 )
        in
            if toBool result1 then (Boolean true, m1)
            else E'( andExpr1, m1 )
        end

  | E'( itree(inode("expr",_), [ andExpr1 ]), m0 ) = E'( andExpr1, m0 )

  (* For <andExpr> and its 2 rules. "and" is short-circuited: if the left side is false the right side is
     not evaluated (rule "false andalso t -> false" from the SOS lecture) *)
  | E'( itree(inode("andExpr",_), [ andExpr1, itree(inode("and",_), []), eqExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( andExpr1, m0 )
        in
            if toBool result1 then E'( eqExpr1, m1 )
            else (Boolean false, m1)
        end

  | E'( itree(inode("andExpr",_), [ eqExpr1 ]), m0 ) = E'( eqExpr1, m0 )

  (* For <eqExpr> and its 3 rules. denotable_value is an equality type, so = and <> work for
     integers and Booleans *)
  | E'( itree(inode("eqExpr",_), [ eqExpr1, itree(inode("=",_), []), relExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( eqExpr1, m0 )
            val (result2, m2) = E'( relExpr1, m1 )
            val finalResult = Boolean( result1 = result2 )
        in
            (finalResult, m2)
        end

  | E'( itree(inode("eqExpr",_), [ eqExpr1, itree(inode("!=",_), []), relExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( eqExpr1, m0 )
            val (result2, m2) = E'( relExpr1, m1 )
            val finalResult = Boolean( result1 <> result2 )
        in
            (finalResult, m2)
        end

  | E'( itree(inode("eqExpr",_), [ relExpr1 ]), m0 ) = E'( relExpr1, m0 )

  (* For <relExpr> and its 3 rules *)
  | E'( itree(inode("relExpr",_), [ addExpr1, itree(inode("<",_), []), addExpr2 ]), m0 ) =
        let
            val (result1, m1) = E'( addExpr1, m0 )
            val (result2, m2) = E'( addExpr2, m1 )
            val finalResult = Boolean( toInt result1 < toInt result2 )
        in
            (finalResult, m2)
        end

  | E'( itree(inode("relExpr",_), [ addExpr1, itree(inode(">",_), []), addExpr2 ]), m0 ) =
        let
            val (result1, m1) = E'( addExpr1, m0 )
            val (result2, m2) = E'( addExpr2, m1 )
            val finalResult = Boolean( toInt result1 > toInt result2 )
        in
            (finalResult, m2)
        end

  | E'( itree(inode("relExpr",_), [ addExpr1 ]), m0 ) = E'( addExpr1, m0 )

  (* For <addExpr> and its 3 rules *)
  | E'( itree(inode("addExpr",_), [ addExpr1, itree(inode("+",_), []), mulExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( addExpr1, m0 )
            val (result2, m2) = E'( mulExpr1, m1 )
            val finalResult = Integer( toInt result1 + toInt result2 )
        in
            (finalResult, m2)
        end

  | E'( itree(inode("addExpr",_), [ addExpr1, itree(inode("-",_), []), mulExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( addExpr1, m0 )
            val (result2, m2) = E'( mulExpr1, m1 )
            val finalResult = Integer( toInt result1 - toInt result2 )
        in
            (finalResult, m2)
        end

  | E'( itree(inode("addExpr",_), [ mulExpr1 ]), m0 ) = E'( mulExpr1, m0 )

  (* For <mulExpr> and its 4 rules. Division by zero is an error (Milestone 2) *)
  | E'( itree(inode("mulExpr",_), [ mulExpr1, itree(inode("*",_), []), unaryExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( mulExpr1, m0 )
            val (result2, m2) = E'( unaryExpr1, m1 )
            val finalResult = Integer( toInt result1 * toInt result2 )
        in
            (finalResult, m2)
        end

  | E'( itree(inode("mulExpr",_), [ mulExpr1, itree(inode("div",_), []), unaryExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( mulExpr1, m0 )
            val (result2, m2) = E'( unaryExpr1, m1 )
        in
            if toInt result2 = 0 then error "\nError: division by zero\n"
            else (Integer( toInt result1 div toInt result2 ), m2)
        end

  | E'( itree(inode("mulExpr",_), [ mulExpr1, itree(inode("mod",_), []), unaryExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( mulExpr1, m0 )
            val (result2, m2) = E'( unaryExpr1, m1 )
        in
            if toInt result2 = 0 then error "\nError: division by zero (mod)\n"
            else (Integer( toInt result1 mod toInt result2 ), m2)
        end

  | E'( itree(inode("mulExpr",_), [ unaryExpr1 ]), m0 ) = E'( unaryExpr1, m0 )

  (* For <unaryExpr> and its 3 rules *)
  | E'( itree(inode("unaryExpr",_), [ itree(inode("-",_), []), unaryExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( unaryExpr1, m0 )
            val finalResult = Integer( ~(toInt result1) )
        in
            (finalResult, m1)
        end

  | E'( itree(inode("unaryExpr",_), [ itree(inode("not",_), []), unaryExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( unaryExpr1, m0 )
            val finalResult = Boolean( not (toBool result1) )
        in
            (finalResult, m1)
        end

  | E'( itree(inode("unaryExpr",_), [ powExpr1 ]), m0 ) = E'( powExpr1, m0 )

  (* For <powExpr> and its 2 rules. The base is evaluated before the exponent (left to right) *)
  | E'( itree(inode("powExpr",_), [ primary1, itree(inode("^",_), []), powExpr1 ]), m0 ) =
        let
            val (result1, m1) = E'( primary1, m0 )
            val (result2, m2) = E'( powExpr1, m1 )
            val finalResult = Integer( exp(toInt result1, toInt result2) )
        in
            (finalResult, m2)
        end

  | E'( itree(inode("powExpr",_), [ primary1 ]), m0 ) = E'( primary1, m0 )

  (* For <primary> and its 10 rules *)

  (* INTEGER: all leaves of the parse tree are strings, so the string is converted to an int
     (lecture: Denotational Semantics for Arithmetic Expressions) *)
  | E'( itree(inode("primary",_), [ integer1 as itree(inode("integer",_), _) ]), m0 ) =
        let
            val num = valOf( Int.fromString( getLeaf(integer1) ) )
        in
            (Integer num, m0)
        end

  (* BOOLEAN *)
  | E'( itree(inode("primary",_), [ itree(inode("true",_), []) ]), m0 ) = (Boolean true, m0)

  | E'( itree(inode("primary",_), [ itree(inode("false",_), []) ]), m0 ) = (Boolean false, m0)

  (* IDENTIFIERS: the r-value of id *)
  | E'( itree(inode("primary",_), [ id as itree(inode("id",_), _) ]), m0 ) =
        let
            val location = getLoc( accessEnv( getLeaf(id), m0 ) )
            val result = accessStore( location, m0 )
        in
            (result, m0)
        end

  (* The four increment/decrement forms are shared by <primary> and <incDec>, so the root of the tree is
     not checked here (it can be "primary" or "incDec"). This lets the ++/-- statement use one equation
     (see M on <incDec> below). *)

  (* id ++ : the value is the value before the increment *)
  | E'( itree(_, [ id as itree(inode("id",_), _), itree(inode("++",_), []) ]), m0 ) =
        let
            val loc = getLoc( accessEnv( getLeaf(id), m0 ) )
            val result1 = accessStore( loc, m0 )
            val newValue = Integer( toInt result1 + 1 )
            val m1 = updateStore( loc, newValue, m0 )
            val finalResult = result1
        in
            (finalResult, m1)
        end

  (* id -- : the value is the value before the decrement *)
  | E'( itree(_, [ id as itree(inode("id",_), _), itree(inode("--",_), []) ]), m0 ) =
        let
            val loc = getLoc( accessEnv( getLeaf(id), m0 ) )
            val result1 = accessStore( loc, m0 )
            val newValue = Integer( toInt result1 - 1 )
            val m1 = updateStore( loc, newValue, m0 )
            val finalResult = result1
        in
            (finalResult, m1)
        end

  (* ++ id : the value is the value after the increment *)
  | E'( itree(_, [ itree(inode("++",_), []), id as itree(inode("id",_), _) ]), m0 ) =
        let
            val loc = getLoc( accessEnv( getLeaf(id), m0 ) )
            val result1 = accessStore( loc, m0 )
            val finalResult = Integer( toInt result1 + 1 )
            val m1 = updateStore( loc, finalResult, m0 )
        in
            (finalResult, m1)
        end

  (* -- id : the value is the value after the decrement *)
  | E'( itree(_, [ itree(inode("--",_), []), id as itree(inode("id",_), _) ]), m0 ) =
        let
            val loc = getLoc( accessEnv( getLeaf(id), m0 ) )
            val result1 = accessStore( loc, m0 )
            val finalResult = Integer( toInt result1 - 1 )
            val m1 = updateStore( loc, finalResult, m0 )
        in
            (finalResult, m1)
        end

  | E'( itree(inode("primary",_), [ itree(inode("(",_), []), expr1, itree(inode(")",_), []) ]), m0 ) =
        E'( expr1, m0 )

  (* absolute value uses Int.abs from the Standard Basis (lecture: The Standard Basis) *)
  | E'( itree(inode("primary",_), [ itree(inode("|",_), []), expr1, itree(inode("|",_), []) ]), m0 ) =
        let
            val (result1, m1) = E'( expr1, m0 )
            val finalResult = Integer( Int.abs( toInt result1 ) )
        in
            (finalResult, m1)
        end

  | E'( itree(inode(x_root,_), children), _ ) = raise General.Fail("\n\nIn E' root = " ^ x_root ^ "\n\n")

  | E' _ = raise Fail("error in Semantics.E' - this should never occur")


(* =========================================================================================================== *)
(* M : parse_expression * model -> model                                                                       *)
(* Mfor is the helper from Milestone 2 section 2.9 that repeats the for loop. M and Mfor call each other, so    *)
(* they are declared together with "and" (lecture: Datatypes).                                                *)
(* =========================================================================================================== *)

(* 2.1 Program *)
fun M( itree(inode("program",_), [ statementList1 ]), m0 ) = M( statementList1, m0 )

  (* 2.2 Statement Lists *)
  | M( itree(inode("statementList",_), [ statement1, statementList1 ]), m0 ) =
        let
            val m1 = M( statement1, m0 )
            val m2 = M( statementList1, m1 )
        in
            m2
        end

  (* epsilon. In the TL parse tree the empty statement list is a statementList node whose only child is an
     empty "" leaf, so any statementList that is not the rule above is epsilon. *)
  | M( itree(inode("statementList",_), _), m0 ) = m0

  (* 2.3 Declarations. new(m0) gives the next unused location (the counter), and updateEnv moves the
     counter forward (lecture: Modeling Program State) *)
  | M( itree(inode("declaration",_), [ type1, id ]), m0 ) =
        let
            val m1 = updateEnv( getLeaf(id), T(type1), new(m0), m0 )
        in
            m1
        end

  (* 2.4 Assignments *)
  | M( itree(inode("assignment",_), [ id, itree(inode(":=",_), []), expr1 ]), m0 ) =
        let
            val (v, m1) = E'( expr1, m0 )
            val loc = getLoc( accessEnv( getLeaf(id), m1 ) )
            val m2 = updateStore( loc, v, m1 )
        in
            m2
        end

  (* 2.5 Increment and Decrement Statements: one equation for all four forms. The value is thrown away and
     only the updated model is kept. *)
  | M( incDec1 as itree(inode("incDec",_), _), m0 ) =
        let
            val (_, m1) = E'( incDec1, m0 )
        in
            m1
        end

  (* 2.6 Print Statements *)
  | M( itree(inode("printStatement",_),
            [ itree(inode("print",_), []), itree(inode("(",_), []), expr1, itree(inode(")",_), []) ]), m0 ) =
        let
            val (result, m1) = E'( expr1, m0 )
            val _ = print( valueToString result ^ "\n" )
        in
            m1
        end

  (* 2.7 If Statements *)
  | M( itree(inode("ifStatement",_),
            [ itree(inode("if",_), []), itree(inode("(",_), []), expr1, itree(inode(")",_), []),
              block1 ]), m0 ) =
        let
            val (condition, m1) = E'( expr1, m0 )
        in
            if toBool condition then M( block1, m1 )
            else m1
        end

  | M( itree(inode("ifStatement",_),
            [ itree(inode("if",_), []), itree(inode("(",_), []), expr1, itree(inode(")",_), []),
              block1, itree(inode("else",_), []), block2 as itree(inode("block",_), _) ]), m0 ) =
        let
            val (condition, m1) = E'( expr1, m0 )
        in
            if toBool condition then M( block1, m1 )
            else M( block2, m1 )
        end

  | M( itree(inode("ifStatement",_),
            [ itree(inode("if",_), []), itree(inode("(",_), []), expr1, itree(inode(")",_), []),
              block1, itree(inode("else",_), []), ifStatement1 as itree(inode("ifStatement",_), _) ]), m0 ) =
        let
            val (condition, m1) = E'( expr1, m0 )
        in
            if toBool condition then M( block1, m1 )
            else M( ifStatement1, m1 )
        end

  (* 2.8 While Loops *)
  | M( whileStatement1 as itree(inode("whileStatement",_),
            [ itree(inode("while",_), []), itree(inode("(",_), []), expr1, itree(inode(")",_), []),
              block1 ]), m0 ) =
        let
            val (condition, m1) = E'( expr1, m0 )
        in
            if toBool condition then M( whileStatement1, M( block1, m1 ) )
            else m1
        end

  (* 2.9 For Loops *)
  | M( itree(inode("forStatement",_),
            [ itree(inode("for",_), []), itree(inode("(",_), []), assignment1, itree(inode(";",_), []),
              expr1, itree(inode(";",_), []), forUpdate1, itree(inode(")",_), []), block1 ]), m0 ) =
        let
            val m1 = M( assignment1, m0 )
        in
            Mfor( expr1, forUpdate1, block1, m1 )
        end

  | M( itree(inode("forUpdate",_), [ assignment1 as itree(inode("assignment",_), _) ]), m0 ) =
        M( assignment1, m0 )

  | M( itree(inode("forUpdate",_), [ incDec1 as itree(inode("incDec",_), _) ]), m0 ) =
        M( incDec1, m0 )

  (* 2.10 Blocks. The environment from before the block is restored and the updated store is kept
     (lecture: Scope). The locations of the block's own variables are given back with deallocate, so the
     store does not grow every time a block runs. *)
  | M( itree(inode("block",_), [ itree(inode("{",_), []), statementList1, itree(inode("}",_), []) ]),
       (env0, counter0, s0) ) =
        let
            val (env1, counter1, s1) = M( statementList1, (env0, counter0, s0) )
            val m2 = (env0, counter0, deallocate(counter0, s1))
        in
            m2
        end

  (* 2.11 Statement Wrappers *)
  | M( itree(inode("statement",_), [ declaration1 as itree(inode("declaration",_), _), itree(inode(";",_), []) ]), m0 ) =
        M( declaration1, m0 )

  | M( itree(inode("statement",_), [ assignment1 as itree(inode("assignment",_), _), itree(inode(";",_), []) ]), m0 ) =
        M( assignment1, m0 )

  | M( itree(inode("statement",_), [ incDec1 as itree(inode("incDec",_), _), itree(inode(";",_), []) ]), m0 ) =
        M( incDec1, m0 )

  | M( itree(inode("statement",_), [ printStatement1 as itree(inode("printStatement",_), _), itree(inode(";",_), []) ]), m0 ) =
        M( printStatement1, m0 )

  | M( itree(inode("statement",_), [ ifStatement1 as itree(inode("ifStatement",_), _) ]), m0 ) =
        M( ifStatement1, m0 )

  | M( itree(inode("statement",_), [ whileStatement1 as itree(inode("whileStatement",_), _) ]), m0 ) =
        M( whileStatement1, m0 )

  | M( itree(inode("statement",_), [ forStatement1 as itree(inode("forStatement",_), _) ]), m0 ) =
        M( forStatement1, m0 )

  | M( itree(inode("statement",_), [ block1 as itree(inode("block",_), _) ]), m0 ) =
        M( block1, m0 )

  | M( itree(inode(x_root,_), children), _ ) = raise General.Fail("\n\nIn M root = " ^ x_root ^ "\n\n")

  | M _ = raise Fail("error in Semantics.M - this should never occur")


(* Mfor(expr, forUpdate, block, model): check the condition, run the body, run the update, repeat *)
and Mfor( expr1, forUpdate1, block1, m0 ) =
        let
            val (condition, m1) = E'( expr1, m0 )
        in
            if toBool condition then
                let
                    val m2 = M( block1, m1 )
                    val m3 = M( forUpdate1, m2 )
                in
                    Mfor( expr1, forUpdate1, block1, m3 )
                end
            else
                m1
        end

(* =========================================================================================================== *)
end (* struct *)
(* =========================================================================================================== *)








