(* ============================================================================================== *) 
datatype lexresult	= SHELL of string * string * {line: word, column: word};
val error 			= fn x => TextIO.output(TextIO.stdOut,x ^ "\n")
val eof 			= fn () => SHELL("","eof",getNextTokenPos(""))
(* ============================================================================================== *)
(* ------------------------------------------------------------------ *)
(* assumes that ">" does not occur as part of a nonterminal symbol *)
fun generateSchemaTokenName( yytext ) =
    let
		fun split(x, []   ) =  raise General.Fail("an_error")
		  | split(x, y::ys) = if x=y then ys else split(x,ys);
													
		fun splitFirst(symbol,[])    = 	[] (* symbol was not in the input list *)
		  | splitFirst(symbol,x::xs) = 	if x = symbol 
						then (* found split point *)
							[]
						else (* keep looking      *)
							x::splitFirst(symbol,xs);
																		
        val s0   = explode(yytext);
        val s1   = split(#"<",s0);
        val s2   = splitFirst(#">",s1);  
    in
        implode(explode("!#schema_variable_") @ s2)        
    end;
	
(* ------------------------------------------------------------------ *)

(* ============================================================================================== *)
%%
%header (functor Target_LexFn(val getNextTokenPos : string -> {line: word, column: word}));

digit        = [0-9];
posDigit     = [1-9];
integer      = 0|{posDigit}{digit}*;
lower        = [a-z];
upper        = [A-Z];
letter       = {lower}|{upper};
id           = {letter}({letter}|{digit})*;
alpha        = [A-Za-z];
alphanumeric = [A-Za-z0-9_];
ws           = [\  \t \n];

%%
{ws}+        => ( getNextTokenPos(yytext); lex()  );

"int"       => ( SHELL("int", yytext, getNextTokenPos(yytext)) );
"bool"      => ( SHELL("bool", yytext, getNextTokenPos(yytext)) );
"if"        => ( SHELL("if", yytext, getNextTokenPos(yytext)) );
"else"      => ( SHELL("else", yytext, getNextTokenPos(yytext)) );
"while"     => ( SHELL("while", yytext, getNextTokenPos(yytext)) );
"for"       => ( SHELL("for", yytext, getNextTokenPos(yytext)) );
"print"     => ( SHELL("print", yytext, getNextTokenPos(yytext)) );
"div"       => ( SHELL("div", yytext, getNextTokenPos(yytext)) );
"mod"       => ( SHELL("mod", yytext, getNextTokenPos(yytext)) );
"and"       => ( SHELL("and", yytext, getNextTokenPos(yytext)) );
"or"        => ( SHELL("or", yytext, getNextTokenPos(yytext)) );
"not"       => ( SHELL("not", yytext, getNextTokenPos(yytext)) );
"true"      => ( SHELL("true", yytext, getNextTokenPos(yytext)) );
"false"     => ( SHELL("false", yytext, getNextTokenPos(yytext)) );

":="    => ( SHELL(":=", yytext, getNextTokenPos(yytext)) );
"("     => ( SHELL("(", yytext, getNextTokenPos(yytext)) );
")"     => ( SHELL(")", yytext, getNextTokenPos(yytext)) );
"{"     => ( SHELL("{", yytext, getNextTokenPos(yytext)) );
"}"     => ( SHELL("}", yytext, getNextTokenPos(yytext)) );
";"     => ( SHELL(";", yytext, getNextTokenPos(yytext)) );
"++"    => ( SHELL("++", yytext, getNextTokenPos(yytext)) );
"--"    => ( SHELL("--", yytext, getNextTokenPos(yytext)) );
"+"     => ( SHELL("+", yytext, getNextTokenPos(yytext)) );
"-"     => ( SHELL("-", yytext, getNextTokenPos(yytext)) );
"*"     => ( SHELL("*", yytext, getNextTokenPos(yytext)) );
"^"     => ( SHELL("^", yytext, getNextTokenPos(yytext)) );
"|"     => ( SHELL("|", yytext, getNextTokenPos(yytext)) );
"<"     => ( SHELL("<", yytext, getNextTokenPos(yytext)) );
">"     => ( SHELL(">", yytext, getNextTokenPos(yytext)) );
"="     => ( SHELL("=", yytext, getNextTokenPos(yytext)) );
"!="    => ( SHELL("!=", yytext, getNextTokenPos(yytext)) );

{integer}   => ( SHELL("integer", yytext, getNextTokenPos(yytext)) );
{id}        => ( SHELL("id", yytext, getNextTokenPos(yytext)) );

 .                            => ( error("ignored an unprintable character: " ^ yytext); getNextTokenPos(yytext); lex()  );
