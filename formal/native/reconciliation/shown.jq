# Print a value on one line as the drivers show it: names and text in single
# quotes, a space after each separator. This is no escape for quoted text.
def shown:
    if type == "object" then "{" + ([to_entries[] | "'" + .key + "': " + (.value | shown)] | join(", ")) + "}"
    elif type == "array" then "[" + (map(shown) | join(", ")) + "]"
    elif type == "string" then "'" + . + "'"
    elif . == true then "True" elif . == false then "False" elif . == null then "None"
    else tostring end;
